import copy
import json
from fractions import Fraction
from pathlib import Path
import sys
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

import verify_zero_float as vzf  # noqa: E402


def load_cert():
    return json.loads((ROOT / "certificates" / "cutoff_cert.json").read_text(encoding="utf-8"))


def test_ast_purity():
    purity = vzf.check_ast_purity(ROOT / "python" / "verify_zero_float.py")
    assert purity == (0, 0, 0)


def test_polynomial_identities():
    vzf.verify_polynomial_identities()


def test_certificate_passes():
    cert = load_cert()
    res = vzf.verify_certificate(cert)
    assert res["r_exp"] == 54
    assert res["R_S_sq"] <= res["r_min"]
    assert res["width_margin"] > 0
    assert res["c1_margin"] > 0
    assert res["ord_margin"] > 0
    assert res["bad_margin"] > 0


def test_rat_ln_lb_rigor():
    # ln(2) > 693/1000 and ln(2) < 694/1000
    ln2_lb = vzf.rat_ln_lb(Fraction(2, 1), 8)
    assert Fraction(693147, 1000000) < ln2_lb < Fraction(693148, 1000000)
    # ln(1/2) <= -ln(2)
    lnhalf_lb = vzf.rat_ln_lb(Fraction(1, 2), 8)
    assert Fraction(-693148, 1000000) < lnhalf_lb < Fraction(-693147, 1000000)


@pytest.mark.parametrize(
    "label,mutator",
    [
        ("r_exp_too_small", lambda d: d.__setitem__("r_exp", 53)),
        ("R_too_big", lambda d: d.__setitem__("R", 31000)),
        ("S_too_small_width", lambda d: d.__setitem__("S", 700000)),
        ("e0_max_too_small", lambda d: d["section2_witnesses"].__setitem__("e0_max", 300)),
        ("u_lo_too_high", lambda d: d["section2_witnesses"].__setitem__("u_lo", "3/10")),
        ("M_str_too_small", lambda d: d["choice1"].__setitem__("M_str", "19/10")),
        ("M_high_too_small", lambda d: d["choice1"].__setitem__("M_high", "7")),
        ("w0_too_small", lambda d: d["choice1"].__setitem__("w0", "1/100")),
        ("w0_too_large", lambda d: d["choice1"].__setitem__("w0", "1/10")),
        ("g_ub_too_small", lambda d: d["choice2"].__setitem__("g_ub", "1")),
        ("u_max_too_small", lambda d: d["section6_7"].__setitem__("u_max", "1/100")),
        ("load_too_small_for_e3", lambda d: d["section6_7"].__setitem__("load", "27/100")),
        ("ord_avail_violated", lambda d: d["section6_7"].__setitem__("load", "3/10")),
        ("row_prob_exceeds_1", lambda d: d["choice1"].__setitem__("a", "26/10")),
        ("m_ord_too_small", lambda d: d["section6_7"].__setitem__("m_ord", "1/100")),
        ("bad_n_int_1_fails", lambda d: d["section6_7"].__setitem__("n_int", 1)),
    ],
)
def test_negative_controls(label, mutator):
    cert = copy.deepcopy(load_cert())
    mutator(cert)
    with pytest.raises(AssertionError):
        vzf.verify_certificate(cert)
import re

def test_python_lean_constant_parity():
    cert = load_cert()
    lean_text = (ROOT / "lean" / "Erdos617" / "Certificate.lean").read_text(encoding="utf-8")

    def read_lean_nat(name):
        m = re.search(rf"def {name} : Nat := (\d+)", lean_text)
        assert m is not None, f"Missing Nat {name} in Certificate.lean"
        return int(m.group(1))

    def read_lean_q(name):
        m = re.search(rf"def {name} : Q := mkRat (-?\d+) (\d+)", lean_text)
        assert m is not None, f"Missing Q {name} in Certificate.lean"
        return Fraction(int(m.group(1)), int(m.group(2)))

    assert read_lean_nat("rExp") == cert["r_exp"]
    assert read_lean_nat("RNat") == cert["R"]
    assert read_lean_nat("KNat") == cert["K"]
    assert read_lean_nat("SNat") == cert["S"]
    assert read_lean_nat("e0MaxNat") == cert["section2_witnesses"]["e0_max"]
    assert read_lean_nat("lnTerms") == cert["section2_witnesses"]["ln_terms"]
    assert read_lean_nat("nInt") == cert["section6_7"]["n_int"]

    pairs = [
        ("tauQ", cert["tau"]),
        ("AQ", cert["A"]),
        ("BQ", cert["B"]),
        ("tQ", cert["t"]),
        ("cQ", cert["c"]),
        ("uLoQ", cert["section2_witnesses"]["u_lo"]),
        ("uHiQ", cert["section2_witnesses"]["u_hi"]),
        ("f1Q", cert["choice1"]["f"]),
        ("L1Q", cert["choice1"]["L"]),
        ("a1Q", cert["choice1"]["a"]),
        ("sig1Q", cert["choice1"]["sig"]),
        ("Mstr1Q", cert["choice1"]["M_str"]),
        ("Mhigh1Q", cert["choice1"]["M_high"]),
        ("g1UbQ", cert["choice1"]["g_ub"]),
        ("g1LbQ", cert["choice1"]["g_lb"]),
        ("sqrtF1LbQ", cert["choice1"]["sqrt_f_lb"]),
        ("sqrtF1BUbQ", cert["choice1"]["sqrt_fB_ub"]),
        ("w0Q", cert["choice1"]["w0"]),
        ("f2Q", cert["choice2"]["f"]),
        ("L2Q", cert["choice2"]["L"]),
        ("a2Q", cert["choice2"]["a"]),
        ("sig2Q", cert["choice2"]["sig"]),
        ("Mstr2Q", cert["choice2"]["M_str"]),
        ("Mhigh2Q", cert["choice2"]["M_high"]),
        ("g2UbQ", cert["choice2"]["g_ub"]),
        ("g2LbQ", cert["choice2"]["g_lb"]),
        ("sqrtF2LbQ", cert["choice2"]["sqrt_f_lb"]),
        ("sqrtF2BUbQ", cert["choice2"]["sqrt_fB_ub"]),
        ("paQ", cert["section6_7"]["pa"]),
        ("poQ", cert["section6_7"]["po"]),
        ("toQ", cert["section6_7"]["to"]),
        ("koQ", cert["section6_7"]["ko"]),
        ("qPriceQ", cert["section6_7"]["q_price"]),
        ("qTaMarginQ", cert["section6_7"]["q_ta_margin"]),
        ("loadQ", cert["section6_7"]["load"]),
        ("epsDeltaQ", cert["section6_7"]["eps_delta"]),
        ("betaZQ", cert["section6_7"]["beta_Z"]),
        ("mOrdQ", cert["section6_7"]["m_ord"]),
        ("sqrtRKLbQ", cert["section6_7"]["sqrt_RK_lb"]),
        ("sqrtBUbQ", cert["section6_7"]["sqrt_B_ub"]),
        ("uMaxQ", cert["section6_7"]["u_max"]),
    ]
    for lean_name, json_val in pairs:
        assert read_lean_q(lean_name) == vzf.parse_q(json_val), f"Parity mismatch for {lean_name}"
