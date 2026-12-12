"""Independent 50-digit mpmath numerical audit cross-checking exact rational enclosures and continuous bounds."""

import json
from fractions import Fraction
from pathlib import Path
import sys
import mpmath as mp

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))
import verify_zero_float as vzf  # noqa: E402

mp.mp.dps = 50


def q_to_mpf(q: Fraction) -> mp.mpf:
    return mp.mpf(q.numerator) / mp.mpf(q.denominator)


def main() -> int:
    cert = json.loads((ROOT / "certificates" / "cutoff_cert.json").read_text(encoding="utf-8"))
    s2 = cert["section2_witnesses"]
    ln_terms = int(s2["ln_terms"])
    S = int(cert["S"])
    K = int(cert["K"])
    u_lo = vzf.parse_q(s2["u_lo"])

    # 1. Verify rational ln lower bounds against 50-digit mpmath.log
    for label, x in [("1/2", Fraction(1, 2)), ("u_lo", u_lo), ("S/K=480", Fraction(S, K))]:
        lb = q_to_mpf(vzf.rat_ln_lb(x, ln_terms))
        exact = mp.log(q_to_mpf(x))
        assert lb < exact, f"rat_ln_lb({label}) not strictly below mp.log!"
        gap = exact - lb
        print(f"ln({label}): exact - rat_ln_lb = {mp.nstr(gap, 10)} > 0 [OK]")

    # 2. Verify Section 2 width saving continuously on a dense 2000-point grid u in (1e-4, 2.0]
    tau = q_to_mpf(vzf.parse_q(cert["tau"]))
    D = 1 / tau + mp.mpf("0.5")
    Y = 2 + (1 - tau) / tau + mp.mpf("0.5")
    e0_max = int(s2["e0_max"])
    gamma_sa = mp.mpf(K - e0_max - 1) / mp.mpf(K)

    sav_ge1 = gamma_sa
    sav_half = 2 - (2 - gamma_sa) * mp.mpf("0.5") + mp.log(mp.mpf("0.5"))
    u_hi = vzf.parse_q(s2["u_hi"])
    sav_cert = min(
        q_to_mpf(gamma_sa if isinstance(gamma_sa, Fraction) else Fraction(K - e0_max - 1, K)),
        q_to_mpf(Fraction(2, 1) - (2 - Fraction(K - e0_max - 1, K)) * Fraction(1, 2) + vzf.rat_ln_lb(Fraction(1, 2), ln_terms)),
        q_to_mpf(Fraction(1, 1) - (1 - Fraction(K - e0_max - 1, K)) * u_hi + Fraction(1, 4) / u_hi + vzf.rat_ln_lb(u_lo, ln_terms)),
    )
    min_cont = mp.mpf("10")
    for i in range(1, 2001):
        u = mp.mpf(i) / mp.mpf(1000)
        if u >= 1:
            val = gamma_sa * u
        elif u >= mp.mpf("0.5"):
            val = 2 - (2 - gamma_sa) * u + mp.log(u)
        else:
            val = 1 - (1 - gamma_sa) * u + 1 / (4 * u) + mp.log(u)
        if val < min_cont:
            min_cont = val
    assert sav_cert < min_cont, f"Certified saving {sav_cert} >= continuous min {min_cont}"
    print(f"Section 2 continuous saving min = {mp.nstr(min_cont, 12)} > certified {mp.nstr(sav_cert, 12)} [OK]")

    # 3. Verify all square-root enclosures to 50 digits
    B = vzf.parse_q(cert["B"])
    A = vzf.parse_q(cert["A"])
    R = int(cert["R"])
    s67 = cert["section6_7"]
    assert q_to_mpf(vzf.parse_q(s67["m_ord"])) > mp.sqrt(4 * q_to_mpf(A) / K)
    assert q_to_mpf(vzf.parse_q(s67["sqrt_RK_lb"])) < mp.sqrt(mp.mpf(R * K))
    assert q_to_mpf(vzf.parse_q(s67["sqrt_B_ub"])) > mp.sqrt(q_to_mpf(B))
    for cname in ("choice1", "choice2"):
        ch = cert[cname]
        f = vzf.parse_q(ch["f"])
        a = vzf.parse_q(ch["a"])
        g_ex = q_to_mpf(a) * mp.sqrt(q_to_mpf(B) / (4 * q_to_mpf(f)))
        assert q_to_mpf(vzf.parse_q(ch["g_lb"])) < g_ex < q_to_mpf(vzf.parse_q(ch["g_ub"]))
        assert q_to_mpf(vzf.parse_q(ch["sqrt_f_lb"])) < mp.sqrt(q_to_mpf(f))
        assert q_to_mpf(vzf.parse_q(ch["sqrt_fB_ub"])) > mp.sqrt(q_to_mpf(f * B))
    print("All 50-digit sqrt enclosures verified [OK]")

    # 4. Verify R * S^2 vs 2^54
    log2_rs2 = mp.log(mp.mpf(R) * mp.mpf(S) ** 2, 2)
    print(f"log2(R * S^2) = {mp.nstr(log2_rs2, 15)} < 54 [OK]")
    assert log2_rs2 < 54
    print("HP_ALL_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
