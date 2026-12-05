import Mathlib
import FormalConjectures.ErdosProblems.«686»
import TaskSupport

/-!
Fixed-k cases of Erdős 686 (N = 4, 25), k ≡ 0 mod 4: square completion for large n,
per-difference monotonicity certificates (kernel-checked walk) for small n.
-/

namespace Bounty

/-- `eva_k8_P k x = (x+1)(x+2)...(x+k)`, by structural recursion (kernel-friendly). -/
def eva_k8_P : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, x => eva_k8_P k x * (x + (k + 1))

theorem eva_k8_P_eq (k x : ℕ) : ∏ i ∈ Finset.Icc 1 k, (x + i) = eva_k8_P k x := by
  induction k with
  | zero => simp [eva_k8_P]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    rfl

theorem eva_k8_P_pos (k x : ℕ) : 0 < eva_k8_P k x := by
  induction k with
  | zero => simp [eva_k8_P]
  | succ k ih =>
    simp only [eva_k8_P]
    exact Nat.mul_pos ih (by omega)

/-- Cross-multiplied monotonicity of `P(n+d)/P(n)` in `n`. -/
theorem eva_k8_cross (k n n' d : ℕ) (h : n ≤ n') :
    eva_k8_P k (n' + d) * eva_k8_P k n ≤ eva_k8_P k (n + d) * eva_k8_P k n' := by
  induction k with
  | zero => simp [eva_k8_P]
  | succ k ih =>
    simp only [eva_k8_P]
    have h2 : (n' + d + (k + 1)) * (n + (k + 1)) ≤ (n + d + (k + 1)) * (n' + (k + 1)) := by
      nlinarith
    calc eva_k8_P k (n' + d) * (n' + d + (k + 1)) * (eva_k8_P k n * (n + (k + 1)))
        = (eva_k8_P k (n' + d) * eva_k8_P k n) * ((n' + d + (k + 1)) * (n + (k + 1))) := by ring
      _ ≤ (eva_k8_P k (n + d) * eva_k8_P k n') * ((n + d + (k + 1)) * (n' + (k + 1))) :=
          Nat.mul_le_mul ih h2
      _ = eva_k8_P k (n + d) * (n + d + (k + 1)) * (eva_k8_P k n' * (n' + (k + 1))) := by ring

theorem eva_k8_mono (k x d d' : ℕ) (h : d ≤ d') : eva_k8_P k (x + d) ≤ eva_k8_P k (x + d') := by
  induction k with
  | zero => simp [eva_k8_P]
  | succ k ih =>
    simp only [eva_k8_P]
    exact Nat.mul_le_mul ih (by omega)

/-- Certificate for one difference `d`: `j = 0` means `P(d) < N P(0)`;
`j = n0 + 1` means `N P(n0) < P(n0+d)` and `P(n0+1+d) < N P(n0+1)`. -/
def eva_k8_good (k N d : ℕ) : ℕ → Bool
  | 0 => Nat.blt (eva_k8_P k d) (N * eva_k8_P k 0)
  | j + 1 => Nat.blt (N * eva_k8_P k j) (eva_k8_P k (j + d)) &&
      Nat.blt (eva_k8_P k (j + 1 + d)) (N * eva_k8_P k (j + 1))

theorem eva_k8_good_sound (k N d j : ℕ) (hg : eva_k8_good k N d j = true) (n : ℕ) :
    eva_k8_P k (n + d) ≠ N * eva_k8_P k n := by
  intro heq
  cases j with
  | zero =>
    simp only [eva_k8_good, Nat.blt_eq] at hg
    have hc := eva_k8_cross k 0 n d (Nat.zero_le n)
    rw [Nat.zero_add, heq] at hc
    have h3 := Nat.mul_lt_mul_of_pos_right hg (eva_k8_P_pos k n)
    nlinarith
  | succ j =>
    simp only [eva_k8_good, Bool.and_eq_true, Nat.blt_eq] at hg
    obtain ⟨g1, g2⟩ := hg
    rcases le_or_gt n j with hn | hn
    · have hc := eva_k8_cross k n j d hn
      rw [heq] at hc
      have h3 := Nat.mul_lt_mul_of_pos_right g1 (eva_k8_P_pos k n)
      nlinarith
    · have hc := eva_k8_cross k (j + 1) n d hn
      rw [heq] at hc
      have h3 := Nat.mul_lt_mul_of_pos_right g2 (eva_k8_P_pos k n)
      nlinarith

/-- Walk over differences `d < Dend`, carrying the certificate index `j`. -/
def eva_k8_walk (k N Dend : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, j =>
    cond (Nat.ble Dend d) true
      (cond (eva_k8_good k N d j) (eva_k8_walk k N Dend f (d + 1) j) (eva_k8_walk k N Dend f d (j + 1)))

theorem eva_k8_walk_sound (k N Dend : ℕ) : ∀ (f d j : ℕ), eva_k8_walk k N Dend f d j = true →
    ∀ d', d ≤ d' → d' < Dend → ∀ n, eva_k8_P k (n + d') ≠ N * eva_k8_P k n := by
  intro f
  induction f with
  | zero => intro d j h; simp [eva_k8_walk] at h
  | succ f ih =>
    intro d j h d' h1 h2 n
    simp only [eva_k8_walk] at h
    cases hb : Nat.ble Dend d with
    | true =>
      rw [Nat.ble_eq] at hb
      omega
    | false =>
      rw [hb] at h
      cases hg : eva_k8_good k N d j with
      | true =>
        rw [hg] at h
        rcases Nat.eq_or_lt_of_le h1 with h3 | h3
        · subst h3; exact eva_k8_good_sound k N d j hg n
        · exact ih (d + 1) j h d' h3 h2 n
      | false =>
        rw [hg] at h
        exact ih d (j + 1) h d' h1 h2 n

theorem eva_k8_bigd (k N F Dend : ℕ) (hD : N * eva_k8_P k F < eva_k8_P k (F + Dend)) (n d : ℕ)
    (hn : n ≤ F) (hd : Dend ≤ d) : eva_k8_P k (n + d) ≠ N * eva_k8_P k n := by
  intro heq
  have hc := eva_k8_cross k n F d hn
  have hm := eva_k8_mono k F Dend d hd
  rw [heq] at hc
  have h3 := Nat.mul_lt_mul_of_pos_right hD (eva_k8_P_pos k n)
  have h4 := Nat.mul_le_mul_right (eva_k8_P k n) hm
  nlinarith

/-- Abstract square-bracketing step: `T + Ex = U^2`, `T + A = V^2`, `0 ≤ Ex < 2U-1`, `A < 2V-1`
force `U = V` and `Ex = A`. -/
theorem eva_k8_uv (T U V Ex A : ℕ) (hU : T + Ex = U * U) (hV : T + A = V * V)
    (hA : A + 1 < 2 * V) (hB : Ex + 1 < 2 * U) : U = V ∧ Ex = A := by
  have hUV : U = V := by
    rcases lt_trichotomy U V with h | h | h
    · obtain ⟨W, rfl⟩ : ∃ W, V = W + 1 := ⟨V - 1, by omega⟩
      have h1 : U * U ≤ W * W := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    · exact h
    · obtain ⟨W, rfl⟩ : ∃ W, U = W + 1 := ⟨U - 1, by omega⟩
      have h1 : V * V ≤ W * W := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
  subst hUV
  exact ⟨rfl, by omega⟩

def eva_k8_Q (M : ℕ) : ℕ := (M ^ 4 + 60 * M ^ 3 + 1308 * M ^ 2 + 12176 * M + 40320)

def eva_k8_S (M : ℕ) : ℕ := (M ^ 2 + 30 * M + 204)

def eva_k8_E (M : ℕ) : ℕ := (64 * M + 1296)

theorem eva_k8_PQ (x : ℕ) : eva_k8_P 8 x = eva_k8_Q (x * (x + 9)) := by
  simp only [eva_k8_P, eva_k8_Q]
  ring

theorem eva_k8_SQ (M : ℕ) : 1 * eva_k8_Q M + eva_k8_E M = eva_k8_S M * eva_k8_S M := by
  simp only [eva_k8_Q, eva_k8_S, eva_k8_E]
  ring

theorem eva_k8_Bx (z : ℕ) (hz : 23 ≤ z) : eva_k8_E z + 1 < 2 * eva_k8_S z := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hz
  have h : eva_k8_E (23 + u) + 2 ≤ 2 * eva_k8_S (23 + u) := Nat.le.intro (by
    simp only [eva_k8_S, eva_k8_E]
    ring : eva_k8_E (23 + u) + 2 + (2 * u ^ 2 + 88 * u + 76) = 2 * eva_k8_S (23 + u))
  omega

def eva_k8_n4_Sq (M : ℕ) : ℕ := (M ^ 2 + 30 * M + 204)

def eva_k8_n4_Eq (M : ℕ) : ℕ := (64 * M + 1296)

theorem eva_k8_n4_Sq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k8_n4_Sq X ≤ eva_k8_n4_Sq Y := by
  simp only [eva_k8_n4_Sq]
  gcongr

theorem eva_k8_n4_Eq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k8_n4_Eq X ≤ eva_k8_n4_Eq Y := by
  simp only [eva_k8_n4_Eq]
  gcongr

theorem eva_k8_n4_A (y : ℕ) (hy : 55 ≤ y) : 4 * eva_k8_E y + 1 < 2 * (2 * eva_k8_S y) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have h : 4 * eva_k8_E (55 + u) + 2 ≤ 2 * (2 * eva_k8_S (55 + u)) := Nat.le.intro (by
    simp only [eva_k8_S, eva_k8_E]
    ring : 4 * eva_k8_E (55 + u) + 2 + (4 * u ^ 2 + 304 * u + 250) = 2 * (2 * eva_k8_S (55 + u)))
  omega

theorem eva_k8_n4_C1 (x y : ℕ) (hy : 55 ≤ y) (h : eva_k8_S x = 2 * eva_k8_S y) : 1 * x < 2 * y := by
  by_contra hc
  have hc' : 2 * y ≤ 1 * x := by omega
  have e1 : 1 * eva_k8_S x = eva_k8_n4_Sq (1 * x) := by
    simp only [eva_k8_S, eva_k8_n4_Sq]
    ring
  have m1 := eva_k8_n4_Sq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : 2 * eva_k8_S (55 + u) + 1 ≤ eva_k8_n4_Sq (2 * (55 + u)) := Nat.le.intro (by
    simp only [eva_k8_S, eva_k8_n4_Sq]
    ring : 2 * eva_k8_S (55 + u) + 1 + (2 * u ^ 2 + 220 * u + 5845) = eva_k8_n4_Sq (2 * (55 + u)))
  rw [h] at e1
  omega

theorem eva_k8_n4_C2 (x y : ℕ) (hy : 55 ≤ y) (h : eva_k8_E x = 4 * eva_k8_E y) : 2 * y < 1 * x := by
  by_contra hc
  have hc' : 1 * x ≤ 2 * y := by omega
  have e1 : 1 * eva_k8_E x = eva_k8_n4_Eq (1 * x) := by
    simp only [eva_k8_E, eva_k8_n4_Eq]
    ring
  have m1 := eva_k8_n4_Eq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : eva_k8_n4_Eq (2 * (55 + u)) + 1 ≤ 4 * eva_k8_E (55 + u) := Nat.le.intro (by
    simp only [eva_k8_E, eva_k8_n4_Eq]
    ring : eva_k8_n4_Eq (2 * (55 + u)) + 1 + (128 * u + 10927) = 4 * eva_k8_E (55 + u))
  rw [h] at e1
  omega

theorem eva_k8_n4_core (x y : ℕ) (hy : 55 ≤ y) (hxy : y ≤ x) (h : eva_k8_Q x = 4 * eva_k8_Q y) : False := by
  have hU := eva_k8_SQ x
  have hV0 := eva_k8_SQ y
  have hV : 1 * eva_k8_Q x + 4 * eva_k8_E y = (2 * eva_k8_S y) * (2 * eva_k8_S y) := by
    rw [h]
    nlinarith
  have hA := eva_k8_n4_A y hy
  have hB := eva_k8_Bx x (by omega)
  obtain ⟨h1, h2⟩ := eva_k8_uv _ _ _ _ _ hU hV hA hB
  have c1 := eva_k8_n4_C1 x y hy h1
  have c2 := eva_k8_n4_C2 x y hy h2
  omega

theorem eva_k8_n4_large (n m : ℕ) (hn : 5 ≤ n) (hm : n ≤ m) (h : eva_k8_P 8 m = 4 * eva_k8_P 8 n) :
    False := by
  rw [eva_k8_PQ, eva_k8_PQ] at h
  have hy : 55 ≤ n * (n + 9) :=
    le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 5 + 9 ≤ n + 9))
  have hxy : n * (n + 9) ≤ m * (m + 9) := Nat.mul_le_mul hm (by omega)
  exact eva_k8_n4_core _ _ hy hxy h

theorem eva_k8_n4_bigD : 4 * eva_k8_P 8 4 < eva_k8_P 8 (4 + 8) := by
  decide +kernel

theorem eva_k8_n4_small (n d : ℕ) (hn : n < 5) (hd : 8 ≤ d) :
    eva_k8_P 8 (n + d) ≠ 4 * eva_k8_P 8 n := by
  exact eva_k8_bigd 8 4 4 8 eva_k8_n4_bigD n d (by omega) (by omega)

theorem no_rep_k8_n4 (n m : ℕ) (hm : n + 8 ≤ m) :
    ∏ i ∈ Finset.Icc 1 8, (m + i) ≠ 4 * ∏ i ∈ Finset.Icc 1 8, (n + i) := by
  rw [eva_k8_P_eq, eva_k8_P_eq]
  intro h
  rcases Nat.lt_or_ge n 5 with hn | hn
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    exact eva_k8_n4_small n d hn (by omega) h
  · exact eva_k8_n4_large n m hn (by omega) h

def eva_k8_n25_Sq (M : ℕ) : ℕ := (M ^ 2 + 30 * M + 204)

def eva_k8_n25_Eq (M : ℕ) : ℕ := (64 * M + 1296)

theorem eva_k8_n25_Sq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k8_n25_Sq X ≤ eva_k8_n25_Sq Y := by
  simp only [eva_k8_n25_Sq]
  gcongr

theorem eva_k8_n25_Eq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k8_n25_Eq X ≤ eva_k8_n25_Eq Y := by
  simp only [eva_k8_n25_Eq]
  gcongr

theorem eva_k8_n25_A (y : ℕ) (hy : 151 ≤ y) : 25 * eva_k8_E y + 1 < 2 * (5 * eva_k8_S y) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have h : 25 * eva_k8_E (151 + u) + 2 ≤ 2 * (5 * eva_k8_S (151 + u)) := Nat.le.intro (by
    simp only [eva_k8_S, eva_k8_E]
    ring : 25 * eva_k8_E (151 + u) + 2 + (10 * u ^ 2 + 1720 * u + 1348) = 2 * (5 * eva_k8_S (151 + u)))
  omega

theorem eva_k8_n25_C1 (x y : ℕ) (hy : 151 ≤ y) (h : eva_k8_S x = 5 * eva_k8_S y) : 1 * x < 3 * y := by
  by_contra hc
  have hc' : 3 * y ≤ 1 * x := by omega
  have e1 : 1 * eva_k8_S x = eva_k8_n25_Sq (1 * x) := by
    simp only [eva_k8_S, eva_k8_n25_Sq]
    ring
  have m1 := eva_k8_n25_Sq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : 5 * eva_k8_S (151 + u) + 1 ≤ eva_k8_n25_Sq (3 * (151 + u)) := Nat.le.intro (by
    simp only [eva_k8_S, eva_k8_n25_Sq]
    ring : 5 * eva_k8_S (151 + u) + 1 + (4 * u ^ 2 + 1148 * u + 81327) = eva_k8_n25_Sq (3 * (151 + u)))
  rw [h] at e1
  omega

theorem eva_k8_n25_C2 (x y : ℕ) (hy : 151 ≤ y) (h : eva_k8_E x = 25 * eva_k8_E y) : 3 * y < 1 * x := by
  by_contra hc
  have hc' : 1 * x ≤ 3 * y := by omega
  have e1 : 1 * eva_k8_E x = eva_k8_n25_Eq (1 * x) := by
    simp only [eva_k8_E, eva_k8_n25_Eq]
    ring
  have m1 := eva_k8_n25_Eq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : eva_k8_n25_Eq (3 * (151 + u)) + 1 ≤ 25 * eva_k8_E (151 + u) := Nat.le.intro (by
    simp only [eva_k8_E, eva_k8_n25_Eq]
    ring : eva_k8_n25_Eq (3 * (151 + u)) + 1 + (1408 * u + 243711) = 25 * eva_k8_E (151 + u))
  rw [h] at e1
  omega

theorem eva_k8_n25_core (x y : ℕ) (hy : 151 ≤ y) (hxy : y ≤ x) (h : eva_k8_Q x = 25 * eva_k8_Q y) : False := by
  have hU := eva_k8_SQ x
  have hV0 := eva_k8_SQ y
  have hV : 1 * eva_k8_Q x + 25 * eva_k8_E y = (5 * eva_k8_S y) * (5 * eva_k8_S y) := by
    rw [h]
    nlinarith
  have hA := eva_k8_n25_A y hy
  have hB := eva_k8_Bx x (by omega)
  obtain ⟨h1, h2⟩ := eva_k8_uv _ _ _ _ _ hU hV hA hB
  have c1 := eva_k8_n25_C1 x y hy h1
  have c2 := eva_k8_n25_C2 x y hy h2
  omega

theorem eva_k8_n25_large (n m : ℕ) (hn : 9 ≤ n) (hm : n ≤ m) (h : eva_k8_P 8 m = 25 * eva_k8_P 8 n) :
    False := by
  rw [eva_k8_PQ, eva_k8_PQ] at h
  have hy : 151 ≤ n * (n + 9) :=
    le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 9 + 9 ≤ n + 9))
  have hxy : n * (n + 9) ≤ m * (m + 9) := Nat.mul_le_mul hm (by omega)
  exact eva_k8_n25_core _ _ hy hxy h

theorem eva_k8_n25_bigD : 25 * eva_k8_P 8 8 < eva_k8_P 8 (8 + 8) := by
  decide +kernel

theorem eva_k8_n25_small (n d : ℕ) (hn : n < 9) (hd : 8 ≤ d) :
    eva_k8_P 8 (n + d) ≠ 25 * eva_k8_P 8 n := by
  exact eva_k8_bigd 8 25 8 8 eva_k8_n25_bigD n d (by omega) (by omega)

theorem no_rep_k8_n25 (n m : ℕ) (hm : n + 8 ≤ m) :
    ∏ i ∈ Finset.Icc 1 8, (m + i) ≠ 25 * ∏ i ∈ Finset.Icc 1 8, (n + i) := by
  rw [eva_k8_P_eq, eva_k8_P_eq]
  intro h
  rcases Nat.lt_or_ge n 9 with hn | hn
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    exact eva_k8_n25_small n d hn (by omega) h
  · exact eva_k8_n25_large n m hn (by omega) h

end Bounty
