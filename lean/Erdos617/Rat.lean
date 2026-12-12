namespace Erdos617

/-- Minimal constructive exact rational numbers (Init-only, zero Mathlib). -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def mkNorm (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  let g := Nat.gcd n.natAbs d
  if hg : 0 < g then
    { num := n / Int.ofNat g
      den := d / g
      den_pos := by
        have hd_ge : g ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_right n.natAbs d)
        exact Nat.div_pos hd_ge hg }
  else
    { num := n, den := d, den_pos := hd }

def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩

def ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1, by omega⟩

def mkRat (n : Int) (d : Nat) (hd : 0 < d := by omega) : Q := mkNorm n d hd

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : Q) : Q :=
  mkNorm (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den)
         (a.den * b.den)
         (Nat.mul_pos a.den_pos b.den_pos)

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  mkNorm (a.num * b.num)
         (a.den * b.den)
         (Nat.mul_pos a.den_pos b.den_pos)

def inv (a : Q) : Q :=
  if hpos : 0 < a.num then
    mkNorm (Int.ofNat a.den) a.num.natAbs (by omega)
  else if hneg : a.num < 0 then
    mkNorm (-Int.ofNat a.den) a.num.natAbs (by omega)
  else
    ofInt 0

def div (a b : Q) : Q := mul a (inv b)

def sq (a : Q) : Q := mul a a

def cube (a : Q) : Q := mul (mul a a) a

def ltB (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

def leB (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

def eqB (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)

def minQ (a b : Q) : Q := if leB a b then a else b

def maxQ (a b : Q) : Q := if leB a b then b else a

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : Neg Q := ⟨neg⟩

def lt (a b : Q) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def le (a b : Q) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

theorem lt_of_ltB {a b : Q} (h : ltB a b = true) : lt a b := by
  unfold lt
  unfold ltB at h
  exact of_decide_eq_true h

theorem le_of_leB {a b : Q} (h : leB a b = true) : le a b := by
  unfold le
  unfold leB at h
  exact of_decide_eq_true h

/-- Exact rational lower bound for ln(x) via range reduction to [3/4, 3/2) and 2*arctanh series. -/
def arctanhSeriesGo (z2 : Q) (terms : Nat) : Nat → Q → Q → Q
  | 0, _, acc => acc
  | j' + 1, p, acc =>
    let idx := terms - (j' + 1)
    let term := mkRat 2 (2 * idx + 1) (by omega) * p
    arctanhSeriesGo z2 terms j' (p * z2) (acc + term)

def arctanhSeries (z : Q) (terms : Nat) : Q :=
  arctanhSeriesGo (z * z) terms terms z (ofInt 0)

def powOddGo (z2 : Q) : Nat → Q → Q
  | 0, p => p
  | k' + 1, p => powOddGo z2 k' (p * z2)

def arctanhUpperTail (z : Q) (terms : Nat) : Q :=
  let z2 := z * z
  let pTail := powOddGo z2 terms z
  arctanhSeries z terms + mkRat 2 (2 * terms + 1) (by omega) * pTail / (ofInt 1 - z2)

def reduceRangeGo : Nat → Int → Q → Int × Q
  | 0, k, y => (k, y)
  | n' + 1, k, y =>
    if leB (mkRat 3 2) y then
      reduceRangeGo n' (k + 1) (y / ofInt 2)
    else if ltB y (mkRat 3 4) then
      reduceRangeGo n' (k - 1) (y * ofInt 2)
    else
      (k, y)

def ratLnLb (x : Q) (terms : Nat) : Q :=
  let ky := reduceRangeGo 32 0 x
  let k := ky.1
  let y := ky.2
  let ln2Term :=
    if decide (0 ≤ k) then
      ofInt k * arctanhSeries (mkRat 1 3) terms
    else
      ofInt k * arctanhUpperTail (mkRat 1 3) terms
  let one := ofInt 1
  let lnyLb :=
    if leB one y then
      arctanhSeries ((y - one) / (y + one)) terms
    else
      let invY := one / y
      neg (arctanhUpperTail ((invY - one) / (invY + one)) terms)
  ln2Term + lnyLb

end Q
end Erdos617
