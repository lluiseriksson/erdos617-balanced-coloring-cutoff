import Erdos617.Rat

namespace Erdos617

open Q

/-- Exact parameters matching certificates/cutoff_cert.json (r >= 2^54). -/
def rExp : Nat := 54
def rMin : Nat := 2 ^ rExp
def RNat : Nat := 30500
def KNat : Nat := 1600
def SNat : Nat := 768000

def rMinQ : Q := ofNat rMin
def RQ : Q := ofNat RNat
def KQ : Q := ofNat KNat
def SQ : Q := ofNat SNat

def tauQ : Q := mkRat 493 1000
def AQ : Q := mkRat 27 40
def BQ : Q := mkRat 29 100
def tQ : Q := mkRat 27 200
def cQ : Q := mkRat 89 1000

-- Section 2 witnesses
def e0MaxNat : Nat := 361
def uLoQ : Q := mkRat 133 500
def uHiQ : Q := mkRat 2661 10000
def lnTerms : Nat := 8

-- Choice 1 parameters & witnesses (exact 1:1 with cutoff_cert.json)
def f1Q : Q := mkRat 17 40
def L1Q : Q := mkRat 533 1000
def a1Q : Q := mkRat 251 100
def sig1Q : Q := mkRat 103 200
def Mstr1Q : Q := mkRat 19419 10000
def Mhigh1Q : Q := mkRat 37357 5000
def g1UbQ : Q := mkRat 10367 10000
def g1LbQ : Q := mkRat 5183 5000
def sqrtF1LbQ : Q := mkRat 6519 10000
def sqrtF1BUbQ : Q := mkRat 3511 10000
def w0Q : Q := mkRat 159 2500

-- Choice 2 parameters & witnesses (exact 1:1 with cutoff_cert.json)
def f2Q : Q := mkRat 211 500
def L2Q : Q := mkRat 67 125
def a2Q : Q := mkRat 249 100
def sig2Q : Q := mkRat 131 250
def Mstr2Q : Q := mkRat 3817 2000
def Mhigh2Q : Q := mkRat 37357 5000
def g2UbQ : Q := mkRat 10321 10000
def g2LbQ : Q := mkRat 129 125
def sqrtF2LbQ : Q := mkRat 406 625
def sqrtF2BUbQ : Q := mkRat 3499 10000

-- Section 6 & 7 parameters & witnesses (exact 1:1 with cutoff_cert.json)
def paQ : Q := mkRat 1 6
def poQ : Q := mkRat 1 6
def toQ : Q := mkRat 67 200
def koQ : Q := mkRat 101 200
def qPriceQ : Q := mkRat 1 100000
def qTaMarginQ : Q := mkRat 1 50000
def loadQ : Q := mkRat 57 200
def epsDeltaQ : Q := mkRat 1 10000
def betaZQ : Q := mkRat 1001 1000
def mOrdQ : Q := mkRat 411 10000
def sqrtRKLbQ : Q := mkRat 698569 100
def sqrtBUbQ : Q := mkRat 2693 5000
def uMaxQ : Q := mkRat 203 5000
def nInt : Nat := 16

-- Derived Section 2 quantities
def oneQ : Q := ofInt 1
def twoQ : Q := ofInt 2
def halfQ : Q := mkRat 1 2
def thirdQ : Q := mkRat 1 3
def quarterQ : Q := mkRat 1 4
def fourQ : Q := ofInt 4

def epsBQ : Q := (oneQ - twoQ * tauQ) / twoQ
def DQ : Q := oneQ / tauQ + halfQ
def YQ : Q := twoQ + (oneQ - tauQ) / tauQ + halfQ
def gammaSaQ : Q := mkRat (Int.ofNat (KNat - e0MaxNat - 1)) KNat (by unfold KNat; omega)
def xMaxQ : Q := AQ / KQ
def invRQ : Q := oneQ / rMinQ

def savGe1Q : Q := gammaSaQ
def savHalfQ : Q := twoQ - (twoQ - gammaSaQ) * halfQ + ratLnLb halfQ lnTerms
def savMidQ : Q := oneQ - (oneQ - gammaSaQ) * uHiQ + quarterQ / uHiQ + ratLnLb uLoQ lnTerms
def savingLbQ : Q := minQ savGe1Q (minQ savHalfQ savMidQ)
def widthUbQ : Q := YQ / AQ + AQ * DQ / (fourQ * BQ) - savingLbQ
def lnSKLbQ : Q := ratLnLb (SQ / KQ) lnTerms

/-- Choice helper computing derived exact rationals for Sections 3–5. -/
structure ChoiceDerived where
  alpha : Q
  J : Q
  charge : Q
  lam : Q
  b : Q
  rowProb : Q
  Cval : Q
  gSq : Q
  mQ : Q
  eStar : Q
  dStar : Q
  Tcoef : Q
  d0Base : Q
  eta : Q

def computeChoice (f L a sig Mstr Mhigh sqrtFLb sqrtFBUb : Q) : ChoiceDerived :=
  let alpha := tQ / (sig * (oneQ - tQ))
  let J := (oneQ + alpha) / (oneQ - xMaxQ)
  let charge := (Mhigh * Mhigh / twoQ - Mhigh + oneQ) / (oneQ - xMaxQ)
  let extraR := Mhigh * DQ / (twoQ * (oneQ - xMaxQ) * rMinQ)
  let prodMin := minQ (sig * (L - sig)) (tauQ * (L - tauQ))
  let filt := J * YQ * (AQ * AQ + oneQ / RQ) / (KQ * KQ * prodMin)
  let lam := charge * BQ / KQ + filt + extraR
  let bSame := (oneQ - sig) * (oneQ + alpha * sig) / (twoQ * sig)
  let b := J + bSame
  let rowProb := a * AQ / (fourQ * f) + b * Mstr * AQ / KQ
  let Cval := a * YQ / (fourQ * f) + b * Mstr * DQ / KQ
  let gSq := a * a * BQ / (fourQ * f)
  let mQ := a - oneQ / L - gSq / twoQ
  let eStar := (J * Mstr / (twoQ * sqrtFLb)) * (DQ / sqrtRKLbQ + BQ * sqrtBUbQ / KQ)
  let dStar := (J * J * Mstr * Mstr / twoQ) * (DQ * DQ / rMinQ + BQ * BQ / (KQ * KQ))
  let Tcoef := twoQ * Mstr * sqrtFBUb / KQ
  let d0Base := b * Mstr * BQ / KQ
  let eta := sq (oneQ + Cval) / (twoQ * RQ)
  { alpha, J, charge, lam, b, rowProb, Cval, gSq, mQ, eStar, dStar, Tcoef, d0Base, eta }

def checkChoiceB (f L sig Mstr Mhigh gUb gLb sqrtFLb sqrtFBUb : Q) (d : ChoiceDerived) : Bool :=
  ltB (f + L + xMaxQ + mOrdQ) oneQ &&
  leB halfQ sig && ltB sig L && ltB tauQ L &&
  ltB (ofInt 0) d.alpha && leB d.alpha oneQ &&
  leB oneQ (Mstr * (sig - invRQ)) &&
  leB oneQ (Mstr * (sig - invRQ + (oneQ - Mstr / twoQ) * xMaxQ)) &&
  leB oneQ (Mhigh * (tQ - invRQ)) &&
  leB oneQ (Mhigh * (tQ - invRQ + (oneQ - Mhigh / twoQ) * xMaxQ)) &&
  leB twoQ Mhigh &&
  ltB d.rowProb oneQ &&
  ltB (ofInt 0) gLb && leB (sq gLb) d.gSq && leB d.gSq (sq gUb) &&
  ltB (ofInt 0) sqrtFLb && leB (sq sqrtFLb) f &&
  ltB (ofInt 0) sqrtFBUb && leB (f * BQ) (sq sqrtFBUb) &&
  ltB (ofInt 0) d.mQ

def c1D : ChoiceDerived := computeChoice f1Q L1Q a1Q sig1Q Mstr1Q Mhigh1Q sqrtF1LbQ sqrtF1BUbQ
def c2D : ChoiceDerived := computeChoice f2Q L2Q a2Q sig2Q Mstr2Q Mhigh2Q sqrtF2LbQ sqrtF2BUbQ

-- Choice 1 contradiction check
def zQ : Q := tQ * cQ - c1D.lam
def PRhsQ : Q := (oneQ - oneQ / (RQ * KQ)) * zQ - sq zQ / twoQ - oneQ / (twoQ * RQ)
def mAQ : Q := a1Q - oneQ / L1Q
def jAQ : Q := twoQ * c1D.eStar / L1Q
def kAQ : Q := c1D.eta + c1D.dStar + sq c1D.eStar / L1Q + sq zQ / twoQ
def d0BQ : Q := c1D.d0Base - zQ
def jBQ : Q := twoQ * c1D.eStar / L1Q + (if leB (ofInt 0) d0BQ then g1UbQ * d0BQ else g1LbQ * d0BQ)
def kBQ : Q := c1D.eta + c1D.dStar + sq c1D.eStar / L1Q + sq d0BQ / twoQ
def PUbQ : Q := sq (w0Q + c1D.eStar) / L1Q + c1D.b * c1D.Tcoef * w0Q + c1D.dStar

-- Choice 2 & Section 6 quantities
def d02Q : Q := c2D.d0Base + c2D.lam
def j2Q : Q := twoQ * c2D.eStar / L2Q + g2UbQ * d02Q
def k02Q : Q := c2D.eta + c2D.dStar + sq c2D.eStar / L2Q + sq d02Q / twoQ
def EZQ : Q := twoQ * (k02Q + sq j2Q / (fourQ * c2D.mQ))
def Z0Q : Q := betaZQ * EZQ
def eaMaxQ : Q := cQ + epsDeltaQ + uMaxQ
def eoQ : Q := (oneQ + oneQ / poQ) * xMaxQ
def ordAvailQ : Q := oneQ - eoQ - twoQ * toQ
def CLoadQ : Q := YQ * sq xMaxQ / (ofInt 6 * sq tQ * (loadQ - twoQ * tQ))

def checkInterval (idx : Nat) : Bool :=
  let uLoI := uMaxQ * mkRat (Int.ofNat idx) nInt (by unfold nInt; omega)
  let uHiI := uMaxQ * mkRat (Int.ofNat (idx + 1)) nInt (by unfold nInt; omega)
  let eaHi := cQ + epsDeltaQ + uHiI + (Z0Q - sq uHiI) / paQ
  let auxHi := thirdQ - twoQ * eaHi - twoQ * qTaMarginQ
  let xRaw := Z0Q - sq uLoI
  let xHi := if ltB xRaw (ofInt 0) then ofInt 0 else xRaw
  let badInt := xHi / sq auxHi + CLoadQ / cube auxHi
  ltB (ofInt 0) auxHi && ltB badInt oneQ

def checkAllIntervalsGo : Nat → Bool
  | 0 => true
  | k + 1 => checkInterval k && checkAllIntervalsGo k

-- Section 7 quantities
def taMaxQ : Q := thirdQ + eaMaxQ / twoQ + qTaMarginQ
def nnOOQ : Q := toQ - eoQ - twoQ * koQ * eoQ - twoQ * qPriceQ
def nnOAOQ : Q := taMaxQ - eoQ - koQ * eoQ - eaMaxQ / twoQ - twoQ * qPriceQ
def nnOAAQ : Q := toQ - eaMaxQ - koQ * eoQ - eaMaxQ / twoQ - twoQ * qPriceQ
def nnAAQ : Q := taMaxQ - twoQ * eaMaxQ - twoQ * qPriceQ

-- Modular kernel-verified certificate theorems (ZERO native_decide, ZERO sorry)

/-- Master scale bound: R * S^2 <= 2^54. -/
theorem cutoff_scale_bound : RNat * SNat * SNat ≤ rMin := by
  decide

/-- Section 2 width-selection and breakpoint-free saving verification. -/
def sec2ValidB : Bool :=
  leB (sq AQ) (fourQ * BQ) &&
  ltB oneQ (epsBQ * rMinQ) &&
  ltB DQ (epsBQ * ofNat (e0MaxNat + 1)) &&
  leB (-(oneQ - gammaSaQ) * sq uLoQ + uLoQ - quarterQ) (ofInt 0) &&
  leB (ofInt 0) (-(oneQ - gammaSaQ) * sq uHiQ + uHiQ - quarterQ) &&
  ltB widthUbQ lnSKLbQ &&
  ltB (YQ / AQ + AQ * DQ / (fourQ * BQ)) (oneQ - KQ / SQ + SQ / (fourQ * KQ)) &&
  ltB (fourQ * AQ / KQ) (sq mOrdQ) &&
  leB (sq sqrtRKLbQ) (RQ * KQ) &&
  leB BQ (sq sqrtBUbQ)

theorem section2_width_valid : sec2ValidB = true := by
  decide

/-- Choice 1 parameter and enclosure verification. -/
theorem choice1_params_valid :
    checkChoiceB f1Q L1Q sig1Q Mstr1Q Mhigh1Q g1UbQ g1LbQ sqrtF1LbQ sqrtF1BUbQ c1D = true := by
  decide

/-- Choice 1 oversample contradiction verification (proving Delta < c). -/
def choice1ContraB : Bool :=
  ltB (ofInt 0) zQ &&
  ltB (ofInt 0) PRhsQ &&
  ltB (ofInt 0) mAQ &&
  ltB jAQ (twoQ * mAQ * w0Q) &&
  ltB (-mAQ * sq w0Q + jAQ * w0Q + kAQ) (ofInt 0) &&
  ltB (ofInt 0) c1D.mQ &&
  ltB jBQ (twoQ * c1D.mQ * w0Q) &&
  ltB (-c1D.mQ * sq w0Q + jBQ * w0Q + kBQ) (ofInt 0) &&
  ltB PUbQ PRhsQ

theorem choice1_contradiction_valid : choice1ContraB = true := by
  decide

/-- Choice 2 parameter and enclosure verification. -/
theorem choice2_params_valid :
    checkChoiceB f2Q L2Q sig2Q Mstr2Q Mhigh2Q g2UbQ g2LbQ sqrtF2LbQ sqrtF2BUbQ c2D = true := by
  decide

/-- Section 6 Chebyshev-Markov decoupling and 16-subinterval (V, X) extension verification. -/
def sec6ValidB : Bool :=
  ltB (ofInt 0) EZQ &&
  ltB (cQ / (sq epsDeltaQ * rMinQ) + oneQ / betaZQ) oneQ &&
  leB Z0Q (sq uMaxQ) &&
  ltB (twoQ * uMaxQ) paQ &&
  ltB (twoQ * tQ) loadQ && leB loadQ (ofInt 3 * tQ) &&
  checkAllIntervalsGo nInt

theorem section6_chebyshev_and_intervals_valid : sec6ValidB = true := by
  decide

/-- Section 7 adaptive pricing, arrival caps, and 3-case pair compatibility verification. -/
def sec7ValidB : Bool :=
  leB (twoQ * paQ) thirdQ &&
  leB (twoQ * poQ) thirdQ &&
  leB (twoQ * poQ) toQ &&
  leB (twoQ * tQ) toQ &&
  leB (loadQ + mOrdQ) ordAvailQ &&
  ltB thirdQ (toQ - koQ * eoQ - qPriceQ) &&
  ltB oneQ (twoQ * (oneQ + koQ) * (toQ - koQ * eoQ - qPriceQ - oneQ / (twoQ * rMinQ))) &&
  ltB (qPriceQ + oneQ / (twoQ * rMinQ)) qTaMarginQ &&
  ltB (ofInt 0) nnOOQ && ltB (sq eoQ + invRQ) (sq nnOOQ) &&
  ltB (ofInt 0) nnOAOQ && ltB (ofInt 0) nnOAAQ && ltB (eoQ * eaMaxQ + invRQ) (nnOAOQ * nnOAAQ) &&
  ltB (ofInt 0) nnAAQ && ltB (sq eaMaxQ + invRQ) (sq nnAAQ)

theorem section7_pricing_valid : sec7ValidB = true := by
  decide

/-- Master theorem certifying all numerical inequalities of the r >= 2^54 cutoff proof. -/
theorem full_certificate_valid :
    RNat * SNat * SNat ≤ rMin ∧
    sec2ValidB = true ∧
    checkChoiceB f1Q L1Q sig1Q Mstr1Q Mhigh1Q g1UbQ g1LbQ sqrtF1LbQ sqrtF1BUbQ c1D = true ∧
    choice1ContraB = true ∧
    checkChoiceB f2Q L2Q sig2Q Mstr2Q Mhigh2Q g2UbQ g2LbQ sqrtF2LbQ sqrtF2BUbQ c2D = true ∧
    sec6ValidB = true ∧
    sec7ValidB = true :=
  ⟨cutoff_scale_bound,
   section2_width_valid,
   choice1_params_valid,
   choice1_contradiction_valid,
   choice2_params_valid,
   section6_chebyshev_and_intervals_valid,
   section7_pricing_valid⟩

end Erdos617
