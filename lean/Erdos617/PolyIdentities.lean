namespace Erdos617

/-- Constructive polynomial normalizer over Int (zero Classical.choice, Init-only). -/
private theorem int_mul_two_left (a : Int) : 2 * a = a + a := by omega
private theorem int_mul_two_right (a : Int) : a * 2 = a + a := by omega
private theorem int_mul_four_left (a : Int) : 4 * a = a + a + a + a := by omega
private theorem int_mul_four_right (a : Int) : a * 4 = a + a + a + a := by omega

macro "int_poly" : tactic =>
  `(tactic| (
    simp only [
      Int.sub_eq_add_neg,
      Int.mul_add, Int.add_mul,
      Int.neg_add, Int.neg_neg,
      Int.neg_mul, Int.mul_neg,
      Int.mul_one, Int.one_mul,
      Int.mul_zero, Int.zero_mul,
      int_mul_two_left, int_mul_two_right, int_mul_four_left, int_mul_four_right,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm,
      Int.add_assoc
    ]
    try omega
  ))

/-- Sum of a list of integers. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

/-- Sum of m*(m-1) over a list of part sizes. -/
def sumPairs : List Int → Int
  | [] => 0
  | m :: ms => m * (m - 1) + sumPairs ms

/-- Sum of squared deviations (m - d)^2 over a list of part sizes. -/
def sumSqDev (d : Int) : List Int → Int
  | [] => 0
  | m :: ms => (m - d) * (m - d) + sumSqDev d ms

/-- Elementary symmetric polynomials e1, e2, e3 over arbitrary lists of integers. -/
def e1 : List Int → Int
  | [] => 0
  | x :: xs => x + e1 xs

def e2 : List Int → Int
  | [] => 0
  | x :: xs => x * e1 xs + e2 xs

def e3 : List Int → Int
  | [] => 0
  | x :: xs => x * e2 xs + e3 xs

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h2 : 0 ≤ -x := by omega
    have h3 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h3]
    exact Int.mul_nonneg h2 h2

/-- 1. Universal Greedy Partition Identity (Equation 1) for arbitrary list length. -/
theorem greedy_partition_identity (ms : List Int) (d X : Int) :
    sumPairs ms + X =
      Int.ofNat ms.length * d * (d - 1)
      + (2 * d - 1) * (sumList ms - Int.ofNat ms.length * d)
      + sumSqDev d ms + X := by
  induction ms with
  | nil => simp [sumPairs, sumList, sumSqDev]
  | cons m rest ih =>
    simp only [sumPairs, sumList, sumSqDev, List.length_cons]
    have hlen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := Int.natCast_succ rest.length
    rw [hlen]
    have hstep :
        m * (m - 1) + (Int.ofNat rest.length * d * (d - 1)
          + (2 * d - 1) * (sumList rest - Int.ofNat rest.length * d) + sumSqDev d rest) =
        (Int.ofNat rest.length + 1) * d * (d - 1)
          + (2 * d - 1) * (m + sumList rest - (Int.ofNat rest.length + 1) * d)
          + ((m - d) * (m - d) + sumSqDev d rest) := by
      int_poly
    omega

/-- 2. Universal Clique-Arrival Identity (Equation 2). -/
theorem clique_arrival_identity (r d n : Int) :
    (r - d + n) * (r - d + n - 1) - (r - d) * (r - d - 1) - 2 * (r - 1) * (n - d) =
      2 * ((r - 1) * d - n * d) + n * (n + 1) := by
  int_poly

/-- 3. Universal Two-Clique Cut Identity. -/
theorem two_clique_cut_identity (r d e : Int) :
    (2 * r - d - e) * (2 * r - d - e - 1) - (r - d) * (r - d - 1) - (r - e) * (r - e - 1)
      - 2 * (r - 1) * (r - d - e) =
      2 * (r - d - e + d * e) := by
  int_poly

/-- 4. Universal Normalized Row-Charge Cleared-Denominator Identity (Equation 4). -/
theorem normalized_row_charge_identity (r d n : Int) :
    2 * r * ((r - 1) * d - n * d) + r * n * (n + 1) =
      2 * d * r * (r - d) + (r * n * n - 2 * r * n * d + 2 * r * d * d + r * n - 2 * r * d) := by
  int_poly

/-- 5a. Randomized 1-or-2 Draw Credit Identity (cleared integer form with scale S). -/
theorem redraw_credit_identity (S qn tn an : Int) :
    qn * (S * S - an * S + an * qn) * S + tn * (S - qn) * (S * S + an * qn) - qn * S * S * S =
      (S - qn) * (tn * S * S - an * (S - tn) * qn) := by
  int_poly

/-- 5b. Randomized 1-or-2 Draw Credit Bound: whenever qn <= S and an * (S - tn) * qn >= tn * S^2,
    rej + t * acc <= q holds. -/
theorem redraw_credit_nonpos (S qn tn an : Int)
    (hq : qn ≤ S)
    (hcond : tn * S * S ≤ an * (S - tn) * qn) :
    qn * (S * S - an * S + an * qn) * S + tn * (S - qn) * (S * S + an * qn) - qn * S * S * S ≤ 0 := by
  rw [redraw_credit_identity]
  have h1 : 0 ≤ S - qn := by omega
  have h2 : 0 ≤ -(tn * S * S - an * (S - tn) * qn) := by omega
  have h3 := Int.mul_nonneg h1 h2
  rw [Int.mul_neg] at h3
  omega

/-- 6. Universal Arc-Cost Quadratic Completion: 4 * rho * n * (S - rho * n) <= S^2. -/
theorem arc_quadratic_completion (rho n S : Int) :
    4 * rho * n * (S - rho * n) ≤ S * S := by
  have hid : S * S - 4 * rho * n * (S - rho * n) = (2 * rho * n - S) * (2 * rho * n - S) := by
    int_poly
  have hsq := int_sq_nonneg (2 * rho * n - S)
  omega

/-- 7a. Universal Signed Count Identity (Equation 7, case l >= 0). -/
theorem signed_count_nonneg (r h H v D q2 P0 Z : Int) :
    let l := v + D
    (H * r - l) * (H * r - l - 1)
      - (r - 1) * (r * H * (H - 1) - 2 * (H - 1) * l)
      - (h * r * (r - 1) - (2 * r - 1) * v + Z - 2 * P0)
      - ((H - h) * r * (r - 1) - (2 * r - 1) * D + q2)
      + Z =
    2 * P0 + r * H * (H - 1) + l * l - q2 - 2 * (H - 1) * l := by
  intro l
  dsimp only [l]
  int_poly

/-- 7b. Universal Signed Count Identity (Equation 7, case l < 0). -/
theorem signed_count_neg (r h H v D q2 P0 Z : Int) :
    let l := v + D
    (H * r - l) * (H * r - l - 1)
      - (r - 1) * (r * H * (H - 1) - 2 * H * l)
      - (h * r * (r - 1) - (2 * r - 1) * v + Z - 2 * P0)
      - ((H - h) * r * (r - 1) - (2 * r - 1) * D + q2)
      + Z =
    2 * P0 + r * H * (H - 1) + l * l - q2 + 2 * (r - H) * l := by
  intro l
  dsimp only [l]
  int_poly

/-- 8. Exact Section 5 Turan Residual Cancellation:
    ((Cd + Cn)*s - Cd)^2 + Cd^2 <= (Cd + Cn)^2 * s^2 for Cd > 0, Cn >= 0, s >= 1. -/
theorem turan_residual_cancellation (Cd Cn s : Int)
    (hCd : 0 < Cd) (hCn : 0 ≤ Cn) (hs : 1 ≤ s) :
    ((Cd + Cn) * s - Cd) * ((Cd + Cn) * s - Cd) + Cd * Cd ≤
      (Cd + Cn) * (Cd + Cn) * s * s := by
  have hid :
      (Cd + Cn) * (Cd + Cn) * s * s - (((Cd + Cn) * s - Cd) * ((Cd + Cn) * s - Cd) + Cd * Cd) =
      2 * Cd * ((Cd + Cn) * s - Cd) := by
    int_poly
  have hsum : Cd ≤ Cd + Cn := by omega
  have hmul : (Cd + Cn) * 1 ≤ (Cd + Cn) * s := Int.mul_le_mul_of_nonneg_left hs (by omega)
  rw [Int.mul_one] at hmul
  have hdiff : 0 ≤ (Cd + Cn) * s - Cd := by omega
  have hprod : 0 ≤ 2 * Cd * ((Cd + Cn) * s - Cd) := Int.mul_nonneg (by omega) hdiff
  omega

/-- 9a. Exact e_3 two-coordinate compression identity over arbitrary finite lists. -/
theorem e3_two_swap_identity (a b d : Int) (rest : List Int) :
    e3 ((a - d) :: (b + d) :: rest) - e3 (a :: b :: rest) =
      -d * (b - a + d) * e1 rest := by
  simp only [e3, e2]
  int_poly

/-- 9b. e_3 strictly decreases when moving mass toward boundary {0, t}. -/
theorem e3_two_swap_decrease (a b d : Int) (rest : List Int)
    (hab : a ≤ b) (hd : 0 ≤ d) (hrest : 0 ≤ e1 rest) :
    e3 ((a - d) :: (b + d) :: rest) ≤ e3 (a :: b :: rest) := by
  have hid := e3_two_swap_identity a b d rest
  have h1 : 0 ≤ b - a + d := by omega
  have h2 : 0 ≤ d * (b - a + d) := Int.mul_nonneg hd h1
  have h3 : 0 ≤ d * (b - a + d) * e1 rest := Int.mul_nonneg h2 hrest
  have h4 : -d * (b - a + d) * e1 rest = -(d * (b - a + d) * e1 rest) := by
    rw [Int.neg_mul, Int.neg_mul]
  omega

/-- 9c. Direct 3-variable sharp lower bound for e3 on [0, t]^3. -/
theorem e3_three_var_lower_bound (u1 u2 u3 t : Int)
    (h1l : 0 ≤ u1) (h1u : u1 ≤ t)
    (h2u : u2 ≤ t)
    (h3l : 0 ≤ u3) (h3u : u3 ≤ t) :
    t * t * (u1 + u2 + u3 - 2 * t) ≤ u1 * u2 * u3 := by
  have hid : u1 * u2 * u3 - t * t * (u1 + u2 + u3 - 2 * t) =
      (t - u1) * (t - u2) * u3 + t * (t - u1) * (t - u3) + t * (t - u2) * (t - u3) := by
    int_poly
  have ha : 0 ≤ t - u1 := by omega
  have hb : 0 ≤ t - u2 := by omega
  have hc : 0 ≤ t - u3 := by omega
  have ht : 0 ≤ t := by omega
  have p1 : 0 ≤ (t - u1) * (t - u2) * u3 := Int.mul_nonneg (Int.mul_nonneg ha hb) h3l
  have p2 : 0 ≤ t * (t - u1) * (t - u3) := Int.mul_nonneg (Int.mul_nonneg ht ha) hc
  have p3 : 0 ≤ t * (t - u2) * (t - u3) := Int.mul_nonneg (Int.mul_nonneg ht hb) hc
  omega

/-- 10. Simultaneous (V, X) monotonicity bound (cleared denominator pa > 0). -/
theorem vx_monotone_le (u1 u2 Z0 pa : Int)
    (hu : u1 ≤ u2) (hsum : u1 + u2 ≤ pa) :
    pa * u1 + (Z0 - u1 * u1) ≤ pa * u2 + (Z0 - u2 * u2) := by
  have hid : (pa * u2 + (Z0 - u2 * u2)) - (pa * u1 + (Z0 - u1 * u1)) =
      (u2 - u1) * (pa - (u1 + u2)) := by
    int_poly
  have h1 : 0 ≤ u2 - u1 := by omega
  have h2 : 0 ≤ pa - (u1 + u2) := by omega
  have h3 : 0 ≤ (u2 - u1) * (pa - (u1 + u2)) := Int.mul_nonneg h1 h2
  omega

/-- 11. Section 7 global pricing contradiction: r * P1 < (r - 1) * (P1 - 1) is impossible for r >= 1, P1 >= 1. -/
theorem pricing_contradiction (r P1 : Int) (hr : 1 ≤ r) (hP : 1 ≤ P1) :
    ¬ (r * P1 < (r - 1) * (P1 - 1)) := by
  intro hlt
  have hexp : (r - 1) * (P1 - 1) = r * P1 - r - P1 + 1 := by int_poly
  omega

end Erdos617
