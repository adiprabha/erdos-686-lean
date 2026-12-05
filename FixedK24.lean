import Mathlib
import FormalConjectures.ErdosProblems.«686»
import TaskSupport

namespace Bounty

/-- Bridge: the rational equation is equivalent to the natural-number equation. -/
theorem bridge_nat (N k n m : ℕ) :
    ((N : ℚ) = (↑(∏ i ∈ Finset.Icc 1 k, (m + i)) : ℚ) / (↑(∏ i ∈ Finset.Icc 1 k, (n + i)) : ℚ)) ↔
      ∏ i ∈ Finset.Icc 1 k, (m + i) = N * ∏ i ∈ Finset.Icc 1 k, (n + i) := by
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 k, (n + i) :=
    Finset.prod_pos (fun i hi => by simp only [Finset.mem_Icc] at hi; omega)
  have hQ : (0 : ℚ) < (↑(∏ i ∈ Finset.Icc 1 k, (n + i)) : ℚ) := by exact_mod_cast hpos
  rw [eq_div_iff hQ.ne', eq_comm]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem bridge_N4 (k n m : ℕ) :
    ((4 : ℚ) = (↑(∏ i ∈ Finset.Icc 1 k, (m + i)) : ℚ) / (↑(∏ i ∈ Finset.Icc 1 k, (n + i)) : ℚ)) ↔
      ∏ i ∈ Finset.Icc 1 k, (m + i) = 4 * ∏ i ∈ Finset.Icc 1 k, (n + i) := by
  rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num]
  exact bridge_nat 4 k n m

theorem bridge_N25 (k n m : ℕ) :
    ((25 : ℚ) = (↑(∏ i ∈ Finset.Icc 1 k, (m + i)) : ℚ) / (↑(∏ i ∈ Finset.Icc 1 k, (n + i)) : ℚ)) ↔
      ∏ i ∈ Finset.Icc 1 k, (m + i) = 25 * ∏ i ∈ Finset.Icc 1 k, (n + i) := by
  rw [show (25 : ℚ) = ((25 : ℕ) : ℚ) by norm_num]
  exact bridge_nat 25 k n m

theorem prod_Icc_len2 (x : ℕ) : ∏ i ∈ Finset.Icc 1 2, (x + i) = (x + 1) * (x + 2) := by
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_singleton]

theorem prod_Icc_len4 (x : ℕ) :
    ∏ i ∈ Finset.Icc 1 4, (x + i) = (x + 1) * (x + 2) * (x + 3) * (x + 4) := by
  rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

/-- k = 2, N = 4: no solution at all (no separation hypothesis needed). -/
theorem no_rep_k2_n4 (n m : ℕ) :
    ∏ i ∈ Finset.Icc 1 2, (m + i) ≠ 4 * ∏ i ∈ Finset.Icc 1 2, (n + i) := by
  rw [prod_Icc_len2, prod_Icc_len2]
  intro h
  rcases le_or_gt m (2 * n + 1) with hm | hm
  · have h1 : (m + 1) * (m + 2) ≤ (2 * n + 2) * (2 * n + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · have h1 : (2 * n + 3) * (2 * n + 4) ≤ (m + 1) * (m + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-- k = 2, N = 25: no solution at all (no separation hypothesis needed). -/
theorem no_rep_k2_n25 (n m : ℕ) :
    ∏ i ∈ Finset.Icc 1 2, (m + i) ≠ 25 * ∏ i ∈ Finset.Icc 1 2, (n + i) := by
  rw [prod_Icc_len2, prod_Icc_len2]
  intro h
  rcases le_or_gt m (5 * n + 5) with hm | hm
  · have h1 : (m + 1) * (m + 2) ≤ (5 * n + 6) * (5 * n + 7) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · have h1 : (5 * n + 7) * (5 * n + 8) ≤ (m + 1) * (m + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-- k = 4, N = 4: no solution at all (no separation hypothesis needed). -/
theorem no_rep_k4_n4 (n m : ℕ) :
    ∏ i ∈ Finset.Icc 1 4, (m + i) ≠ 4 * ∏ i ∈ Finset.Icc 1 4, (n + i) := by
  rw [prod_Icc_len4, prod_Icc_len4]
  intro h
  have hm : (m + 1) * (m + 2) * (m + 3) * (m + 4) + 1 =
      (m ^ 2 + 5 * m + 5) * (m ^ 2 + 5 * m + 5) := by ring
  have hn : (n + 1) * (n + 2) * (n + 3) * (n + 4) + 1 =
      (n ^ 2 + 5 * n + 5) * (n ^ 2 + 5 * n + 5) := by ring
  have hX5 : 5 ≤ m ^ 2 + 5 * m + 5 := Nat.le_add_left 5 _
  have hY5 : 5 ≤ n ^ 2 + 5 * n + 5 := Nat.le_add_left 5 _
  generalize m ^ 2 + 5 * m + 5 = X at hm hX5
  generalize n ^ 2 + 5 * n + 5 = Y at hn hY5
  generalize (m + 1) * (m + 2) * (m + 3) * (m + 4) = A at hm h
  generalize (n + 1) * (n + 2) * (n + 3) * (n + 4) = B at hn h
  rcases le_or_gt (X + 1) (2 * Y) with hc | hc
  · have h1 : (X + 1) * (X + 1) ≤ (2 * Y) * (2 * Y) := Nat.mul_le_mul hc hc
    nlinarith
  · have h1 : (2 * Y) * (2 * Y) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-- k = 4, N = 25: no solution at all (no separation hypothesis needed). -/
theorem no_rep_k4_n25 (n m : ℕ) :
    ∏ i ∈ Finset.Icc 1 4, (m + i) ≠ 25 * ∏ i ∈ Finset.Icc 1 4, (n + i) := by
  rw [prod_Icc_len4, prod_Icc_len4]
  intro h
  have hm : (m + 1) * (m + 2) * (m + 3) * (m + 4) + 1 =
      (m ^ 2 + 5 * m + 5) * (m ^ 2 + 5 * m + 5) := by ring
  have hn : (n + 1) * (n + 2) * (n + 3) * (n + 4) + 1 =
      (n ^ 2 + 5 * n + 5) * (n ^ 2 + 5 * n + 5) := by ring
  have hX5 : 5 ≤ m ^ 2 + 5 * m + 5 := Nat.le_add_left 5 _
  have hY5 : 5 ≤ n ^ 2 + 5 * n + 5 := Nat.le_add_left 5 _
  generalize m ^ 2 + 5 * m + 5 = X at hm hX5
  generalize n ^ 2 + 5 * n + 5 = Y at hn hY5
  generalize (m + 1) * (m + 2) * (m + 3) * (m + 4) = A at hm h
  generalize (n + 1) * (n + 2) * (n + 3) * (n + 4) = B at hn h
  have hYY : 25 ≤ Y * Y := Nat.mul_le_mul hY5 hY5
  rcases lt_trichotomy (X + 1) (5 * Y) with hc | hc | hc
  · have h1 : (X + 2) * (X + 2) ≤ (5 * Y) * (5 * Y) := Nat.mul_le_mul hc hc
    have h2 : X ≤ 5 := by nlinarith
    have h3 : X * X ≤ 5 * 5 := Nat.mul_le_mul h2 h2
    nlinarith
  · have h1 : (X + 1) * (X + 1) = (5 * Y) * (5 * Y) := by rw [hc]
    have h2 : 2 * X = 23 := by nlinarith
    omega
  · have h1 : (5 * Y) * (5 * Y) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-- Skeleton: the natural-number statement for N = 4 refutes the `four` variant. -/
theorem skeleton_N4
    (H : ∀ k ≥ 2, ∀ n m : ℕ, n + k ≤ m →
      ∏ i ∈ Finset.Icc 1 k, (m + i) ≠ 4 * ∏ i ∈ Finset.Icc 1 k, (n + i)) :
    ¬ (fcTypeOfName% "Erdos686.erdos_686.variants.four") := by
  intro hT
  obtain ⟨k, hk, n, m, hm, heq⟩ := hT.mp trivial
  exact H k hk n m hm ((bridge_N4 k n m).mp heq)

/-- Skeleton: the natural-number statement for N = 25 refutes the `twenty_five` variant. -/
theorem skeleton_N25
    (H : ∀ k ≥ 2, ∀ n m : ℕ, n + k ≤ m →
      ∏ i ∈ Finset.Icc 1 k, (m + i) ≠ 25 * ∏ i ∈ Finset.Icc 1 k, (n + i)) :
    ¬ (fcTypeOfName% "Erdos686.erdos_686.variants.twenty_five") := by
  intro hT
  obtain ⟨k, hk, n, m, hm, heq⟩ := hT.mp trivial
  exact H k hk n m hm ((bridge_N25 k n m).mp heq)

/-- No witness of the `four` shape with k = 2 or k = 4. -/
theorem no_witness_k2_k4_N4 :
    ¬ ∃ k ≥ 2, (k = 2 ∨ k = 4) ∧ ∃ n : ℕ, ∃ m ≥ n + k,
      (4 : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ) := by
  rintro ⟨k, -, hk, n, m, -, heq⟩
  rw [bridge_N4] at heq
  rcases hk with rfl | rfl
  · exact no_rep_k2_n4 n m heq
  · exact no_rep_k4_n4 n m heq

/-- No witness of the `twenty_five` shape with k = 2 or k = 4. -/
theorem no_witness_k2_k4_N25 :
    ¬ ∃ k ≥ 2, (k = 2 ∨ k = 4) ∧ ∃ n : ℕ, ∃ m ≥ n + k,
      (25 : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ) := by
  rintro ⟨k, -, hk, n, m, -, heq⟩
  rw [bridge_N25] at heq
  rcases hk with rfl | rfl
  · exact no_rep_k2_n25 n m heq
  · exact no_rep_k4_n25 n m heq

end Bounty
