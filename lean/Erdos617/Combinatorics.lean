import Erdos617.PolyIdentities

namespace Erdos617

/-- Abstract Inductive Independent Transversal Step (Lemma 2.3):
    If 4*H <= m^2, Tcur > 0, m*Tprev <= 2*Tcur, and Tnext >= m*Tcur - H*Tprev,
    then m*Tcur <= 2*Tnext and Tnext > 0. -/
theorem transversal_step_ratio (m H Tprev Tcur Tnext : Int)
    (hm : 0 < m)
    (hH : 0 ≤ H)
    (h4H : 4 * H ≤ m * m)
    (hpos : 0 < Tcur)
    (hih : m * Tprev ≤ 2 * Tcur)
    (hrec : m * Tcur - H * Tprev ≤ Tnext) :
    m * Tcur ≤ 2 * Tnext ∧ 0 < Tnext := by
  have h1 : 2 * H * (m * Tprev) ≤ 2 * H * (2 * Tcur) :=
    Int.mul_le_mul_of_nonneg_left hih (by omega)
  have h2 : (4 * H) * Tcur ≤ (m * m) * Tcur :=
    Int.mul_le_mul_of_nonneg_right h4H (by omega)
  have heq1 : 2 * H * (2 * Tcur) = (4 * H) * Tcur := by
    have a1 : 2 * H * (2 * Tcur) = 2 * (H * (2 * Tcur)) := Int.mul_assoc 2 H (2 * Tcur)
    have a2 : H * (2 * Tcur) = 2 * (H * Tcur) := by
      calc H * (2 * Tcur) = (H * 2) * Tcur := (Int.mul_assoc H 2 Tcur).symm
        _ = (2 * H) * Tcur := by rw [Int.mul_comm H 2]
        _ = 2 * (H * Tcur) := Int.mul_assoc 2 H Tcur
    have a3 : (4 * H) * Tcur = 4 * (H * Tcur) := Int.mul_assoc 4 H Tcur
    omega
  have heq2 : 2 * H * (m * Tprev) = 2 * m * (H * Tprev) := by
    calc 2 * H * (m * Tprev) = 2 * (H * (m * Tprev)) := Int.mul_assoc 2 H (m * Tprev)
      _ = 2 * ((H * m) * Tprev) := by rw [Int.mul_assoc H m Tprev]
      _ = 2 * ((m * H) * Tprev) := by rw [Int.mul_comm H m]
      _ = 2 * (m * (H * Tprev)) := by rw [Int.mul_assoc m H Tprev]
      _ = (2 * m) * (H * Tprev) := (Int.mul_assoc 2 m (H * Tprev)).symm
  have h3 : 2 * m * (H * Tprev) ≤ (m * m) * Tcur := by omega
  have h4 : 2 * m * (m * Tcur - H * Tprev) ≤ 2 * m * Tnext :=
    Int.mul_le_mul_of_nonneg_left hrec (by omega)
  have h5 : 2 * m * (m * Tcur - H * Tprev) = 2 * ((m * m) * Tcur) - 2 * m * (H * Tprev) := by
    rw [Int.mul_sub]
    have a1 : 2 * m * (m * Tcur) = 2 * ((m * m) * Tcur) := by
      calc 2 * m * (m * Tcur) = 2 * (m * (m * Tcur)) := Int.mul_assoc 2 m (m * Tcur)
        _ = 2 * ((m * m) * Tcur) := by rw [Int.mul_assoc m m Tcur]
    omega
  have h6 : (m * m) * Tcur ≤ 2 * m * Tnext := by omega
  have h7 : m * (m * Tcur) ≤ m * (2 * Tnext) := by
    have a1 : m * (m * Tcur) = (m * m) * Tcur := (Int.mul_assoc m m Tcur).symm
    have a2 : m * (2 * Tnext) = 2 * m * Tnext := by
      calc m * (2 * Tnext) = (m * 2) * Tnext := (Int.mul_assoc m 2 Tnext).symm
        _ = (2 * m) * Tnext := by rw [Int.mul_comm m 2]
    omega
  have hratio : m * Tcur ≤ 2 * Tnext := by
    cases Int.le_total (m * Tcur) (2 * Tnext) with
    | inl h => exact h
    | inr h =>
      have hsub : m * (m * Tcur - 2 * Tnext) ≤ 0 := by
        rw [Int.mul_sub]
        omega
      cases Int.lt_or_eq_of_le h with
      | inr _ => omega
      | inl _ =>
        have hge1 : 1 ≤ m * Tcur - 2 * Tnext := by omega
        have hposm := Int.mul_le_mul_of_nonneg_left hge1 (by omega : 0 ≤ m)
        rw [Int.mul_one] at hposm
        omega
  have hmT : 0 < m * Tcur := Int.mul_pos hm hpos
  exact ⟨hratio, by omega⟩

/-- Full Inductive Independent Transversal Theorem over all k : Nat. -/
theorem transversal_positive_all (m H : Int) (T : Nat → Int)
    (hm : 0 < m)
    (hH : 0 ≤ H)
    (h4H : 4 * H ≤ m * m)
    (hT0 : T 0 = 1)
    (hT1 : m ≤ T 1)
    (hRec : ∀ k : Nat, m * T (k + 1) - H * T k ≤ T (k + 2)) :
    ∀ k : Nat, m * T k ≤ 2 * T (k + 1) ∧ 0 < T (k + 1) := by
  intro k
  induction k with
  | zero =>
    rw [hT0, Int.mul_one, Nat.zero_add]
    exact ⟨by omega, by omega⟩
  | succ j ih =>
    exact transversal_step_ratio m H (T j) (T (j + 1)) (T (j + 2))
      hm hH h4H ih.2 ih.1 (hRec j)

/-- Exact Global Row-Net Sum Bound: if every row pair (net, d) satisfies net <= (r - 1) * d,
    then sum of nets <= (r - 1) * sum of ds. -/
theorem row_net_sum_le (r : Int) :
    ∀ (pairs : List (Int × Int)),
      (∀ p : Int × Int, p ∈ pairs → p.1 ≤ (r - 1) * p.2) →
      sumList (pairs.map Prod.fst) ≤ (r - 1) * sumList (pairs.map Prod.snd)
  | [], _ => by dsimp [sumList, List.map]; rw [Int.mul_zero]; exact Int.le_refl 0
  | (n, d) :: rest, hall => by
    simp only [List.map_cons, sumList]
    have hhead : n ≤ (r - 1) * d := hall (n, d) (List.Mem.head rest)
    have htail : sumList (rest.map Prod.fst) ≤ (r - 1) * sumList (rest.map Prod.snd) :=
      row_net_sum_le r rest (fun p hp => hall p (List.Mem.tail (n, d) hp))
    rw [Int.mul_add]
    omega

/-- Section 8 Double-Counting Contradiction over arbitrary finite lists of row nets and deficits. -/
theorem section7_double_count_contradiction (r P1 : Int) (rowNets deficits : List Int)
    (hr : 1 ≤ r)
    (hP1 : 1 ≤ P1)
    (hdef : sumList deficits = P1 - 1)
    (hrow : sumList rowNets ≤ (r - 1) * sumList deficits)
    (hpt : r * P1 < sumList rowNets) : False := by
  have hlt : r * P1 < (r - 1) * (P1 - 1) := by
    rw [hdef] at hrow
    omega
  exact pricing_contradiction r P1 hr hP1 hlt

end Erdos617
