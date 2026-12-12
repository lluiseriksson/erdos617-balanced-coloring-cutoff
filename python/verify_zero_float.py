"""AST-pure (0, 0, 0) zero-float exact rational verifier for Erdos-Gyarfas #617 (r >= 2^54)."""

import ast
import json
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path


def parse_q(val) -> Fraction:
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        if "/" in val:
            num_s, den_s = val.split("/")
            return Fraction(int(num_s), int(den_s))
        return Fraction(int(val), 1)
    raise TypeError(f"Unsupported rational encoding: {type(val)}")


def rat_ln_lb(x: Fraction, terms: int) -> Fraction:
    """Exact rational lower bound for ln(x) (x > 0) via range reduction + 2*arctanh series."""
    if x <= 0:
        raise ValueError("ln requires x > 0")
    k = 0
    y = x
    three_halves = Fraction(3, 2)
    three_quarters = Fraction(3, 4)
    while y >= three_halves:
        y = y / 2
        k += 1
    while y < three_quarters:
        y = y * 2
        k -= 1
    z2 = Fraction(1, 3)
    z2_sq = z2 * z2
    ln2_lb = Fraction(0, 1)
    p = z2
    for j in range(terms):
        ln2_lb += Fraction(2, 2 * j + 1) * p
        p *= z2_sq
    ln2_ub = ln2_lb + Fraction(2, 2 * terms + 1) * p / (1 - z2_sq)
    if y >= 1:
        zy = (y - 1) / (y + 1)
        zy_sq = zy * zy
        lny_lb = Fraction(0, 1)
        p = zy
        for j in range(terms):
            lny_lb += Fraction(2, 2 * j + 1) * p
            p *= zy_sq
    else:
        inv_y = Fraction(1, 1) / y
        zy = (inv_y - 1) / (inv_y + 1)
        zy_sq = zy * zy
        lny_ub = Fraction(0, 1)
        p = zy
        for j in range(terms):
            lny_ub += Fraction(2, 2 * j + 1) * p
            p *= zy_sq
        lny_ub += Fraction(2, 2 * terms + 1) * p / (1 - zy_sq)
        lny_lb = -lny_ub
    return (k * ln2_lb if k >= 0 else k * ln2_ub) + lny_lb


def verify_polynomial_identities() -> None:
    """Verify all universal multivariate polynomial identities by exact integer-grid interpolation."""
    # 1. Greedy partition identity (Eq. 1): degree <= 2 in each var -> 3 points sufficient
    for m0, m1, m2, d, X in product(range(3), repeat=5):
        p = 3
        n = m0 + m1 + m2
        lhs = m0 * (m0 - 1) + m1 * (m1 - 1) + m2 * (m2 - 1) + X
        rhs = (
            p * d * (d - 1)
            + (2 * d - 1) * (n - p * d)
            + (m0 - d) ** 2
            + (m1 - d) ** 2
            + (m2 - d) ** 2
            + X
        )
        assert lhs == rhs, "Greedy partition identity failed"

    # 2. Clique-arrival identity (Eq. 2): degree <= 2
    for r, d, n in product(range(4), repeat=3):
        lhs = (r - d + n) * (r - d + n - 1) - (r - d) * (r - d - 1) - 2 * (r - 1) * (n - d)
        rhs = 2 * ((r - 1) * d - n * d) + n * (n + 1)
        assert lhs == rhs, "Clique-arrival identity failed"

    # 3. Two-clique cut identity: degree <= 2
    for r, d, e in product(range(4), repeat=3):
        lhs = (
            (2 * r - d - e) * (2 * r - d - e - 1)
            - (r - d) * (r - d - 1)
            - (r - e) * (r - e - 1)
            - 2 * (r - 1) * (r - d - e)
        )
        rhs = 2 * (r - d - e + d * e)
        assert lhs == rhs, "Two-clique cut identity failed"

    # 4. Normalized row charge expansion (Eq. 4): clear denominator (r - d) * r^2
    for r, d, n in product(range(1, 5), range(4), range(4)):
        if r == d:
            continue
        x = Fraction(d, r)
        m = Fraction(n, r)
        lhs = Fraction((r - 1) * d - n * d + n * (n + 1) // 2, r * (r - d))
        # Exact identity without rounding n(n+1)/2:
        lhs_exact = (Fraction((r - 1) * d - n * d, 1) + Fraction(n * (n + 1), 2)) / Fraction(r * (r - d), 1)
        rhs = x + (m * m / 2 - m * x + x * x + (m / 2 - x) / r) / (1 - x)
        assert lhs_exact == rhs, "Normalized row charge identity failed"

    # 5. Randomized 1-or-2 draw credit identity: degree <= 2
    for q, t, a in product(range(4), repeat=3):
        lhs = q * (1 - a + a * q) + t * (1 - q) * (1 + a * q) - q
        rhs = (1 - q) * (t - a * (1 - t) * q)
        assert lhs == rhs, "Redraw credit identity failed"

    # 6. Arc-cost quadratic completion: 4*rho*n*(S - rho*n) + (2*rho*n - S)^2 = S^2
    for rho, n, S in product(range(4), repeat=3):
        lhs = 4 * rho * n * (S - rho * n) + (2 * rho * n - S) ** 2
        rhs = S * S
        assert lhs == rhs, "Arc quadratic completion failed"

    # 7. Signed count identity (Eq. 7) for both l >= 0 and l < 0: degree <= 2
    for r, h, H, v, D, q2, P0, Z in product(range(3), repeat=8):
        l = v + D
        total = (H * r - l) * (H * r - l - 1)
        target_w = h * r * (r - 1) - (2 * r - 1) * v + Z - 2 * P0
        target_c = (H - h) * r * (r - 1) - (2 * r - 1) * D + q2
        other_pos = (r - 1) * (r * H * (H - 1) - 2 * (H - 1) * l)
        rhs_pos = 2 * P0 + r * H * (H - 1) + l * l - q2 - 2 * (H - 1) * l
        assert total - other_pos - target_w - target_c + Z == rhs_pos, "Signed count l>=0 failed"
        other_neg = (r - 1) * (r * H * (H - 1) - 2 * H * l)
        rhs_neg = 2 * P0 + r * H * (H - 1) + l * l - q2 + 2 * (r - H) * l
        assert total - other_neg - target_w - target_c + Z == rhs_neg, "Signed count l<0 failed"

    # 8. Elementary symmetric polynomial e_3 two-coordinate compression identity:
    # e_3(a-d, b+d, rest) - e_3(a, b, rest) = -d*(b - a + d) * S_rest
    for a, b, d, c1, c2 in product(range(3), repeat=5):
        def e3(vals):
            n_v = len(vals)
            tot = 0
            for i in range(n_v):
                for j in range(i + 1, n_v):
                    for k in range(j + 1, n_v):
                        tot += vals[i] * vals[j] * vals[k]
            return tot
        diff = e3([a - d, b + d, c1, c2]) - e3([a, b, c1, c2])
        expected = -d * (b - a + d) * (c1 + c2)
        assert diff == expected, "e_3 two-swap identity failed"

    # 9. Simultaneous (V, X) monotonicity identity:
    # (u2 + (Z0 - u2^2)/pa) - (u1 + (Z0 - u1^2)/pa) = (u2 - u1) * (1 - (u1 + u2)/pa)
    for u1, u2, Z0, pa in product(range(1, 4), repeat=4):
        lhs = (Fraction(u2, 1) + Fraction(Z0 - u2 * u2, pa)) - (Fraction(u1, 1) + Fraction(Z0 - u1 * u1, pa))
        rhs = Fraction(u2 - u1, 1) * (1 - Fraction(u1 + u2, pa))
        assert lhs == rhs, "(V, X) monotonicity identity failed"


def verify_certificate(cert: dict) -> dict:
    """Verify every single rational inequality of the r >= 2^54 cutoff certificate."""
    r_exp = int(cert["r_exp"])
    r_min = 1 << r_exp
    R = int(cert["R"])
    K = int(cert["K"])
    S = int(cert["S"])

    assert R > 0 and K > 1 and S > K, "Invalid R, K, S"
    assert R * S * S <= r_min, f"R*S^2 = {R*S*S} exceeds 2^{r_exp} = {r_min}"

    tau = parse_q(cert["tau"])
    A = parse_q(cert["A"])
    B = parse_q(cert["B"])
    t = parse_q(cert["t"])
    c_val = parse_q(cert["c"])

    assert 0 < tau < Fraction(1, 2), "tau must lie in (0, 1/2)"
    assert A > 0 and B > 0 and t > 0 and c_val > 0
    assert A * A <= 4 * B, "Section 2 requires Q_i <= a_i^2 (A^2 <= 4B)"

    # Section 2: Exact width selection with breakpoint-free saving
    eps_b = (1 - 2 * tau) / 2
    assert eps_b > 0 and eps_b * r_min > 1, "b0 = floor((1-eps_b)*r) must exceed 2*tau*r"
    D = Fraction(1, 1) / tau + Fraction(1, 2)
    Y = Fraction(2, 1) + (1 - tau) / tau + Fraction(1, 2)

    s2 = cert["section2_witnesses"]
    e0_max = int(s2["e0_max"])
    # Must satisfy eps_b * (e0_max + 1) > D so integer e0 = F + q1 <= e0_max
    assert eps_b * (e0_max + 1) > D, "e0_max is not a valid upper bound on floor(D/eps_b)"
    assert e0_max < K - 1, "Need at least one set-aside clique"
    gamma_sa = Fraction(K - e0_max - 1, K)

    u_lo = parse_q(s2["u_lo"])
    u_hi = parse_q(s2["u_hi"])
    ln_terms = int(s2["ln_terms"])
    assert 0 < u_lo < u_hi <= Fraction(1, 2)
    # Bracket unique root u* of -(1 - gamma_sa)*u^2 + u - 1/4 = 0 in (0, 1/2]
    assert -(1 - gamma_sa) * u_lo * u_lo + u_lo - Fraction(1, 4) <= 0, "u_lo > u*"
    assert -(1 - gamma_sa) * u_hi * u_hi + u_hi - Fraction(1, 4) >= 0, "u_hi < u*"

    sav_ge1 = gamma_sa
    sav_half = Fraction(2, 1) - (2 - gamma_sa) * Fraction(1, 2) + rat_ln_lb(Fraction(1, 2), ln_terms)
    sav_mid = Fraction(1, 1) - (1 - gamma_sa) * u_hi + Fraction(1, 4) / u_hi + rat_ln_lb(u_lo, ln_terms)
    saving_lb = min(sav_ge1, sav_half, sav_mid)

    width_ub = Y / A + A * D / (4 * B) - saving_lb
    ln_SK_lb = rat_ln_lb(Fraction(S, K), ln_terms)
    assert width_ub < ln_SK_lb, "Section 2 width inequality failed"
    # Case 3 (u < K/S): 1 - K/S + S/(4K) > Y/A + A*D/(4B)
    assert 1 - Fraction(K, S) + Fraction(S, 4 * K) > Y / A + A * D / (4 * B), "Section 2 Case 3 failed"

    s67 = cert["section6_7"]
    x_max = A / K
    m_ord = parse_q(s67["m_ord"])
    sqrt_RK_lb = parse_q(s67["sqrt_RK_lb"])
    sqrt_B_ub = parse_q(s67["sqrt_B_ub"])
    assert m_ord > 0 and m_ord * m_ord > 4 * A / K, "m_ord^2 <= 4*A/K"
    assert sqrt_RK_lb > 0 and sqrt_RK_lb * sqrt_RK_lb <= R * K, "sqrt_RK_lb invalid"
    assert sqrt_B_ub > 0 and sqrt_B_ub * sqrt_B_ub >= B, "sqrt_B_ub invalid"

    def check_choice(tag: str, ch: dict) -> dict:
        f = parse_q(ch["f"])
        L = parse_q(ch["L"])
        a = parse_q(ch["a"])
        sig = parse_q(ch["sig"])
        M_str = parse_q(ch["M_str"])
        M_high = parse_q(ch["M_high"])
        g_ub = parse_q(ch["g_ub"])
        g_lb = parse_q(ch["g_lb"])
        sqrt_f_lb = parse_q(ch["sqrt_f_lb"])
        sqrt_fB_ub = parse_q(ch["sqrt_fB_ub"])

        assert f > 0 and L > 0 and a > 0
        assert f + L + x_max + m_ord < 1, f"{tag}: ordinary sublist completion fails"
        assert Fraction(1, 2) <= sig < L, f"{tag}: sig must satisfy 1/2 <= sig < L"
        assert tau < L, f"{tag}: tau must be < L"

        alpha = t / (sig * (1 - t))
        assert 0 < alpha <= 1, f"{tag}: redraw probability alpha out of (0, 1]"
        J = (1 + alpha) / (1 - x_max)

        # Universal arrival caps: check BOTH endpoints x=0 and x=x_max (linearity in x)
        inv_r = Fraction(1, r_min)
        assert M_str > 0
        assert M_str * (sig - inv_r) >= 1, f"{tag}: M_str fails at x=0"
        assert M_str * (sig - inv_r + (1 - M_str / 2) * x_max) >= 1, f"{tag}: M_str fails at x=x_max"
        assert M_high > 0
        assert M_high * (t - inv_r) >= 1, f"{tag}: M_high fails at x=0"
        assert M_high * (t - inv_r + (1 - M_high / 2) * x_max) >= 1, f"{tag}: M_high fails at x=x_max"
        assert M_high >= 2, f"{tag}: expect M_high >= 2 so m=M_high*x dominates m=0"

        charge = (M_high * M_high / 2 - M_high + 1) / (1 - x_max)
        extra_r = M_high * D / (2 * (1 - x_max) * r_min)
        prod_min = min(sig * (L - sig), tau * (L - tau))
        assert prod_min > 0
        filt = J * Y * (A * A + Fraction(1, R)) / (K * K * prod_min)
        lam = charge * B / K + filt + extra_r

        b_same = (1 - sig) * (1 + alpha * sig) / (2 * sig)
        b = J + b_same
        row_prob = a * A / (4 * f) + b * M_str * A / K
        assert row_prob < 1, f"{tag}: row_prob >= 1"

        C_val = a * Y / (4 * f) + b * M_str * D / K
        g_sq = a * a * B / (4 * f)
        assert g_lb > 0 and g_lb * g_lb <= g_sq <= g_ub * g_ub, f"{tag}: g enclosure invalid"
        assert sqrt_f_lb > 0 and sqrt_f_lb * sqrt_f_lb <= f, f"{tag}: sqrt_f_lb invalid"
        assert sqrt_fB_ub > 0 and sqrt_fB_ub * sqrt_fB_ub >= f * B, f"{tag}: sqrt_fB_ub invalid"

        m_q = a - Fraction(1, 1) / L - g_sq / 2
        assert m_q > 0, f"{tag}: m_q <= 0"

        e_star = (J * M_str / (2 * sqrt_f_lb)) * (D / sqrt_RK_lb + B * sqrt_B_ub / K)
        d_star = (J * J * M_str * M_str / 2) * (D * D / r_min + B * B / (K * K))
        T_coef = 2 * M_str * sqrt_fB_ub / K
        d0_base = b * M_str * B / K
        eta = (1 + C_val) ** 2 / (2 * R)

        return {
            "f": f, "L": L, "a": a, "sig": sig, "alpha": alpha, "J": J, "b": b,
            "lam": lam, "C": C_val, "g_ub": g_ub, "g_lb": g_lb, "m_q": m_q,
            "e_star": e_star, "d_star": d_star, "T_coef": T_coef, "d0_base": d0_base, "eta": eta,
        }

    p1 = check_choice("Choice1", cert["choice1"])
    p2 = check_choice("Choice2", cert["choice2"])

    # Choice 1: Oversample contradiction proving Delta < c
    z = t * c_val - p1["lam"]
    assert z > 0, "Choice 1: z <= 0"
    P_rhs = (1 - Fraction(1, R * K)) * z - z * z / 2 - Fraction(1, 2 * R)
    assert P_rhs > 0, "Choice 1: P_rhs <= 0"

    w0 = parse_q(cert["choice1"]["w0"])
    assert w0 > 0
    mA = p1["a"] - Fraction(1, 1) / p1["L"]
    jA = 2 * p1["e_star"] / p1["L"]
    kA = p1["eta"] + p1["d_star"] + p1["e_star"] ** 2 / p1["L"] + z * z / 2
    assert mA > 0 and 2 * mA * w0 > jA and -mA * w0 * w0 + jA * w0 + kA < 0, "Choice 1 Case A tail fails"

    d0B = p1["d0_base"] - z
    mB = p1["m_q"]
    jB = 2 * p1["e_star"] / p1["L"] + (p1["g_ub"] * d0B if d0B >= 0 else p1["g_lb"] * d0B)
    kB = p1["eta"] + p1["d_star"] + p1["e_star"] ** 2 / p1["L"] + d0B * d0B / 2
    assert mB > 0 and 2 * mB * w0 > jB and -mB * w0 * w0 + jB * w0 + kB < 0, "Choice 1 Case B tail fails"

    P_ub = (w0 + p1["e_star"]) ** 2 / p1["L"] + p1["b"] * p1["T_coef"] * w0 + p1["d_star"]
    assert P_ub < P_rhs, "Choice 1 contradiction P_ub < P_rhs fails"

    # Choice 2: Stability bound E[Z] <= EZ
    d0_2 = p2["d0_base"] + p2["lam"]
    j2 = 2 * p2["e_star"] / p2["L"] + p2["g_ub"] * d0_2
    k0_2 = p2["eta"] + p2["d_star"] + p2["e_star"] ** 2 / p2["L"] + d0_2 * d0_2 / 2
    EZ = 2 * (k0_2 + j2 * j2 / (4 * p2["m_q"]))
    assert EZ > 0

    # Section 6: Chebyshev + Markov decoupling
    pa = parse_q(s67["pa"])
    po = parse_q(s67["po"])
    to = parse_q(s67["to"])
    ko = parse_q(s67["ko"])
    q_price = parse_q(s67["q_price"])
    q_ta_margin = parse_q(s67["q_ta_margin"])
    load = parse_q(s67["load"])
    eps_delta = parse_q(s67["eps_delta"])
    beta_Z = parse_q(s67["beta_Z"])
    u_max = parse_q(s67["u_max"])
    n_int = int(s67["n_int"])

    assert beta_Z > 1 and eps_delta > 0
    assert c_val / (eps_delta * eps_delta * r_min) + Fraction(1, 1) / beta_Z < 1, "Chebyshev+Markov union bound >= 1"

    Z0 = beta_Z * EZ
    assert u_max > 0 and u_max * u_max >= Z0, "u_max^2 < Z0"
    assert 2 * u_max < pa, "Need 2*u_max < pa for monotonicity of ea(u)"
    ea_max = c_val + eps_delta + u_max

    # Section 6 & 7: Trimmed ordinary cliques + adaptive auxiliary threshold
    eo = (1 + Fraction(1, 1) / po) * x_max
    assert 2 * pa <= Fraction(1, 3), "2*pa must be <= 1/3 <= ta(omega)"
    assert 2 * po <= Fraction(1, 3), "2*po must be <= 1/3 <= ta(omega)"
    assert 2 * po <= to and 2 * t <= to, "Need max(2*to, to+2*t, to+2*po) = 2*to"
    ord_avail = 1 - eo - 2 * to
    assert ord_avail >= load + m_ord, "Ordinary available fraction insufficient"

    # Section 7 pricing & arrival caps
    assert to - ko * eo - q_price > Fraction(1, 3), "Ord net payment <= 1/3"
    assert 2 * (1 + ko) * (to - ko * eo - q_price - Fraction(1, 2 * r_min)) > 1, "Ord arrival cap <= 1"
    assert q_ta_margin > q_price + Fraction(1, 2 * r_min), "Aux adaptive margin insufficient"

    # Section 7 3-case pair compatibility inequalities (checked at worst-case ea = ea_max)
    inv_r = Fraction(1, r_min)
    nn_oo = to - eo - 2 * ko * eo - 2 * q_price
    assert nn_oo > 0 and nn_oo * nn_oo > eo * eo + inv_r, "Pair ord-ord fails"
    ta_max = Fraction(1, 3) + ea_max / 2 + q_ta_margin
    nn_oa_o = ta_max - eo - ko * eo - ea_max / 2 - 2 * q_price
    nn_oa_a = to - ea_max - ko * eo - ea_max / 2 - 2 * q_price
    assert nn_oa_o > 0 and nn_oa_a > 0 and nn_oa_o * nn_oa_a > eo * ea_max + inv_r, "Pair ord-aux fails"
    nn_aa = ta_max - 2 * ea_max - 2 * q_price
    assert nn_aa > 0 and nn_aa * nn_aa > ea_max * ea_max + inv_r, "Pair aux-aux fails"

    # Section 6 simultaneous (V, X) extension check via n_int exact rational subintervals
    assert 2 * t < load <= 3 * t, "load must lie in (2t, 3t] for e_3 bound"
    C_load = Y * x_max * x_max / (6 * t * t * (load - 2 * t))
    worst_bad = Fraction(0, 1)
    for idx in range(n_int):
        u_lo_i = u_max * Fraction(idx, n_int)
        u_hi_i = u_max * Fraction(idx + 1, n_int)
        ea_hi = c_val + eps_delta + u_hi_i + (Z0 - u_hi_i * u_hi_i) / pa
        aux_hi = Fraction(1, 3) - 2 * ea_hi - 2 * q_ta_margin
        assert aux_hi > 0, f"Subinterval {idx}: aux_hi <= 0"
        X_hi = Z0 - u_lo_i * u_lo_i
        if X_hi < 0:
            X_hi = Fraction(0, 1)
        bad_int = X_hi / (aux_hi * aux_hi) + C_load / (aux_hi ** 3)
        assert bad_int < 1, f"Subinterval {idx}: bad_int >= 1"
        if bad_int > worst_bad:
            worst_bad = bad_int

    return {
        "r_exp": r_exp,
        "R_S_sq": R * S * S,
        "r_min": r_min,
        "width_margin": ln_SK_lb - width_ub,
        "c1_margin": P_rhs - P_ub,
        "ord_margin": ord_avail - load - m_ord,
        "bad_margin": 1 - worst_bad,
        "n_int": n_int,
    }


def check_ast_purity(filepath: Path) -> tuple[int, int, int]:
    """Verify (float_literals, float_calls, forbidden_imports) == (0, 0, 0)."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    forbidden = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                bad_imports += 1
    return (float_lits, float_calls, bad_imports)


def main() -> int:
    here = Path(__file__).resolve()
    purity = check_ast_purity(here)
    assert purity == (0, 0, 0), f"AST purity violated: {purity}"

    cert_path = here.parent.parent / "certificates" / "cutoff_cert.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    verify_polynomial_identities()
    summary = verify_certificate(cert)

    print(f"AST_PURITY = {purity}")
    print(f"POLY_IDENTITIES = 9/9 PASS")
    print(f"CUTOFF_VERIFIED: R * S^2 = {summary['R_S_sq']} <= 2^{summary['r_exp']} = {summary['r_min']}")
    print(f"MARGINS_POSITIVE: width={summary['width_margin'] > 0}, c1={summary['c1_margin'] > 0}, ord={summary['ord_margin'] > 0}, bad({summary['n_int']} ints)={summary['bad_margin'] > 0}")
    print("ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
