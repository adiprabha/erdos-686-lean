import Mathlib
import FormalConjectures.ErdosProblems.«686»
import TaskSupport

/-!
Fixed-k cases of Erdős 686 (N = 4, 25), k ≡ 0 mod 4: square completion for large n,
per-difference monotonicity certificates (kernel-checked walk) for small n.
-/

namespace Bounty

/-- `eva_k16_P k x = (x+1)(x+2)...(x+k)`, by structural recursion (kernel-friendly). -/
def eva_k16_P : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, x => eva_k16_P k x * (x + (k + 1))

theorem eva_k16_P_eq (k x : ℕ) : ∏ i ∈ Finset.Icc 1 k, (x + i) = eva_k16_P k x := by
  induction k with
  | zero => simp [eva_k16_P]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    rfl

theorem eva_k16_P_pos (k x : ℕ) : 0 < eva_k16_P k x := by
  induction k with
  | zero => simp [eva_k16_P]
  | succ k ih =>
    simp only [eva_k16_P]
    exact Nat.mul_pos ih (by omega)

/-- Cross-multiplied monotonicity of `P(n+d)/P(n)` in `n`. -/
theorem eva_k16_cross (k n n' d : ℕ) (h : n ≤ n') :
    eva_k16_P k (n' + d) * eva_k16_P k n ≤ eva_k16_P k (n + d) * eva_k16_P k n' := by
  induction k with
  | zero => simp [eva_k16_P]
  | succ k ih =>
    simp only [eva_k16_P]
    have h2 : (n' + d + (k + 1)) * (n + (k + 1)) ≤ (n + d + (k + 1)) * (n' + (k + 1)) := by
      nlinarith
    calc eva_k16_P k (n' + d) * (n' + d + (k + 1)) * (eva_k16_P k n * (n + (k + 1)))
        = (eva_k16_P k (n' + d) * eva_k16_P k n) * ((n' + d + (k + 1)) * (n + (k + 1))) := by ring
      _ ≤ (eva_k16_P k (n + d) * eva_k16_P k n') * ((n + d + (k + 1)) * (n' + (k + 1))) :=
          Nat.mul_le_mul ih h2
      _ = eva_k16_P k (n + d) * (n + d + (k + 1)) * (eva_k16_P k n' * (n' + (k + 1))) := by ring

theorem eva_k16_mono (k x d d' : ℕ) (h : d ≤ d') : eva_k16_P k (x + d) ≤ eva_k16_P k (x + d') := by
  induction k with
  | zero => simp [eva_k16_P]
  | succ k ih =>
    simp only [eva_k16_P]
    exact Nat.mul_le_mul ih (by omega)

/-- Certificate for one difference `d`: `j = 0` means `P(d) < N P(0)`;
`j = n0 + 1` means `N P(n0) < P(n0+d)` and `P(n0+1+d) < N P(n0+1)`. -/
def eva_k16_good (k N d : ℕ) : ℕ → Bool
  | 0 => Nat.blt (eva_k16_P k d) (N * eva_k16_P k 0)
  | j + 1 => Nat.blt (N * eva_k16_P k j) (eva_k16_P k (j + d)) &&
      Nat.blt (eva_k16_P k (j + 1 + d)) (N * eva_k16_P k (j + 1))

theorem eva_k16_good_sound (k N d j : ℕ) (hg : eva_k16_good k N d j = true) (n : ℕ) :
    eva_k16_P k (n + d) ≠ N * eva_k16_P k n := by
  intro heq
  cases j with
  | zero =>
    simp only [eva_k16_good, Nat.blt_eq] at hg
    have hc := eva_k16_cross k 0 n d (Nat.zero_le n)
    rw [Nat.zero_add, heq] at hc
    have h3 := Nat.mul_lt_mul_of_pos_right hg (eva_k16_P_pos k n)
    nlinarith
  | succ j =>
    simp only [eva_k16_good, Bool.and_eq_true, Nat.blt_eq] at hg
    obtain ⟨g1, g2⟩ := hg
    rcases le_or_gt n j with hn | hn
    · have hc := eva_k16_cross k n j d hn
      rw [heq] at hc
      have h3 := Nat.mul_lt_mul_of_pos_right g1 (eva_k16_P_pos k n)
      nlinarith
    · have hc := eva_k16_cross k (j + 1) n d hn
      rw [heq] at hc
      have h3 := Nat.mul_lt_mul_of_pos_right g2 (eva_k16_P_pos k n)
      nlinarith

/-- Walk over differences `d < Dend`, carrying the certificate index `j`. -/
def eva_k16_walk (k N Dend : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, j =>
    cond (Nat.ble Dend d) true
      (cond (eva_k16_good k N d j) (eva_k16_walk k N Dend f (d + 1) j) (eva_k16_walk k N Dend f d (j + 1)))

theorem eva_k16_walk_sound (k N Dend : ℕ) : ∀ (f d j : ℕ), eva_k16_walk k N Dend f d j = true →
    ∀ d', d ≤ d' → d' < Dend → ∀ n, eva_k16_P k (n + d') ≠ N * eva_k16_P k n := by
  intro f
  induction f with
  | zero => intro d j h; simp [eva_k16_walk] at h
  | succ f ih =>
    intro d j h d' h1 h2 n
    simp only [eva_k16_walk] at h
    cases hb : Nat.ble Dend d with
    | true =>
      rw [Nat.ble_eq] at hb
      omega
    | false =>
      rw [hb] at h
      cases hg : eva_k16_good k N d j with
      | true =>
        rw [hg] at h
        rcases Nat.eq_or_lt_of_le h1 with h3 | h3
        · subst h3; exact eva_k16_good_sound k N d j hg n
        · exact ih (d + 1) j h d' h3 h2 n
      | false =>
        rw [hg] at h
        exact ih d (j + 1) h d' h1 h2 n

theorem eva_k16_bigd (k N F Dend : ℕ) (hD : N * eva_k16_P k F < eva_k16_P k (F + Dend)) (n d : ℕ)
    (hn : n ≤ F) (hd : Dend ≤ d) : eva_k16_P k (n + d) ≠ N * eva_k16_P k n := by
  intro heq
  have hc := eva_k16_cross k n F d hn
  have hm := eva_k16_mono k F Dend d hd
  rw [heq] at hc
  have h3 := Nat.mul_lt_mul_of_pos_right hD (eva_k16_P_pos k n)
  have h4 := Nat.mul_le_mul_right (eva_k16_P k n) hm
  nlinarith

/-- Abstract square-bracketing step: `T + Ex = U^2`, `T + A = V^2`, `0 ≤ Ex < 2U-1`, `A < 2V-1`
force `U = V` and `Ex = A`. -/
theorem eva_k16_uv (T U V Ex A : ℕ) (hU : T + Ex = U * U) (hV : T + A = V * V)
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

def eva_k16_Q (M : ℕ) : ℕ := (M ^ 8 + 408 * M ^ 7 + 71400 * M ^ 6 + 6980608 * M ^ 5 + 415574928 * M ^ 4 + 15357322368 * M ^ 3 + 341977178880 * M ^ 2 + 4160840140800 * M + 20922789888000)

def eva_k16_S (M : ℕ) : ℕ := (M ^ 4 + 204 * M ^ 3 + 14892 * M ^ 2 + 452336 * M + 4625088)

def eva_k16_E (M : ℕ) : ℕ := (2088960 * M ^ 3 + 384299008 * M ^ 2 + 23347470336 * M + 468649119744)

theorem eva_k16_PQ (x : ℕ) : eva_k16_P 16 x = eva_k16_Q (x * (x + 17)) := by
  simp only [eva_k16_P, eva_k16_Q]
  ring

theorem eva_k16_SQ (M : ℕ) : 1 * eva_k16_Q M + eva_k16_E M = eva_k16_S M * eva_k16_S M := by
  simp only [eva_k16_Q, eva_k16_S, eva_k16_E]
  ring

theorem eva_k16_Bx (z : ℕ) (hz : 1044460 ≤ z) : eva_k16_E z + 1 < 2 * eva_k16_S z := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hz
  have h : eva_k16_E (1044460 + u) + 2 ≤ 2 * eva_k16_S (1044460 + u) := Nat.le.intro (by
    simp only [eva_k16_S, eva_k16_E]
    ring : eva_k16_E (1044460 + u) + 2 + (2 * u ^ 4 + 6267128 * u ^ 3 + 6546148964216 * u ^ 2 + 2279197535950634656 * u + 76038563228638590) = 2 * eva_k16_S (1044460 + u))
  omega

def eva_k16_n4_Sq (M : ℕ) : ℕ := (M ^ 4 + 408 * M ^ 3 + 59568 * M ^ 2 + 3618688 * M + 74001408)

def eva_k16_n4_Eq (M : ℕ) : ℕ := (2088960 * M ^ 3 + 768598016 * M ^ 2 + 93389881344 * M + 3749192957952)

theorem eva_k16_n4_Sq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k16_n4_Sq X ≤ eva_k16_n4_Sq Y := by
  simp only [eva_k16_n4_Sq]
  gcongr

theorem eva_k16_n4_Eq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k16_n4_Eq X ≤ eva_k16_n4_Eq Y := by
  simp only [eva_k16_n4_Eq]
  gcongr

theorem eva_k16_n4_A (y : ℕ) (hy : 2088940 ≤ y) : 4 * eva_k16_E y + 1 < 2 * (2 * eva_k16_S y) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have h : 4 * eva_k16_E (2088940 + u) + 2 ≤ 2 * (2 * eva_k16_S (2088940 + u)) := Nat.le.intro (by
    simp only [eva_k16_S, eva_k16_E]
    ring : 4 * eva_k16_E (2088940 + u) + 2 + (4 * u ^ 4 + 25068016 * u ^ 3 + 52367119126256 * u ^ 2 + 36464994862120156480 * u + 1216022300862814974) = 2 * (2 * eva_k16_S (2088940 + u)))
  omega

theorem eva_k16_n4_C1 (x y : ℕ) (hy : 2088940 ≤ y) (h : eva_k16_S x = 2 * eva_k16_S y) : 2 * x < 3 * y := by
  by_contra hc
  have hc' : 3 * y ≤ 2 * x := by omega
  have e1 : 16 * eva_k16_S x = eva_k16_n4_Sq (2 * x) := by
    simp only [eva_k16_S, eva_k16_n4_Sq]
    ring
  have m1 := eva_k16_n4_Sq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : 32 * eva_k16_S (2088940 + u) + 1 ≤ eva_k16_n4_Sq (3 * (2088940 + u)) := Nat.le.intro (by
    simp only [eva_k16_S, eva_k16_n4_Sq]
    ring : 32 * eva_k16_S (2088940 + u) + 1 + (49 * u ^ 4 + 409436728 * u ^ 3 + 1282947200686128 * u ^ 2 + 1786686067919174151552 * u + 933080226339566846727324671) = eva_k16_n4_Sq (3 * (2088940 + u)))
  rw [h] at e1
  omega

theorem eva_k16_n4_C2 (x y : ℕ) (hy : 2088940 ≤ y) (h : eva_k16_E x = 4 * eva_k16_E y) : 3 * y < 2 * x := by
  by_contra hc
  have hc' : 2 * x ≤ 3 * y := by omega
  have e1 : 8 * eva_k16_E x = eva_k16_n4_Eq (2 * x) := by
    simp only [eva_k16_E, eva_k16_n4_Eq]
    ring
  have m1 := eva_k16_n4_Eq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : eva_k16_n4_Eq (3 * (2088940 + u)) + 1 ≤ 32 * eva_k16_E (2088940 + u) := Nat.le.intro (by
    simp only [eva_k16_E, eva_k16_n4_Eq]
    ring : eva_k16_n4_Eq (3 * (2088940 + u)) + 1 + (10444800 * u ^ 3 + 65461061722112 * u ^ 2 + 136755469626714849280 * u + 95232483343798142201593855) = 32 * eva_k16_E (2088940 + u))
  rw [h] at e1
  omega

theorem eva_k16_n4_core (x y : ℕ) (hy : 2088940 ≤ y) (hxy : y ≤ x) (h : eva_k16_Q x = 4 * eva_k16_Q y) : False := by
  have hU := eva_k16_SQ x
  have hV0 := eva_k16_SQ y
  have hV : 1 * eva_k16_Q x + 4 * eva_k16_E y = (2 * eva_k16_S y) * (2 * eva_k16_S y) := by
    rw [h]
    nlinarith
  have hA := eva_k16_n4_A y hy
  have hB := eva_k16_Bx x (by omega)
  obtain ⟨h1, h2⟩ := eva_k16_uv _ _ _ _ _ hU hV hA hB
  have c1 := eva_k16_n4_C1 x y hy h1
  have c2 := eva_k16_n4_C2 x y hy h2
  omega

theorem eva_k16_n4_large (n m : ℕ) (hn : 1437 ≤ n) (hm : n ≤ m) (h : eva_k16_P 16 m = 4 * eva_k16_P 16 n) :
    False := by
  rw [eva_k16_PQ, eva_k16_PQ] at h
  have hy : 2088940 ≤ n * (n + 17) :=
    le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 1437 + 17 ≤ n + 17))
  have hxy : n * (n + 17) ≤ m * (m + 17) := Nat.mul_le_mul hm (by omega)
  exact eva_k16_n4_core _ _ hy hxy h

theorem eva_k16_n4_walk0 : eva_k16_walk 16 4 131 1544 16 0 = true := by
  decide +kernel

theorem eva_k16_n4_bigD : 4 * eva_k16_P 16 1436 < eva_k16_P 16 (1436 + 131) := by
  decide +kernel

theorem eva_k16_n4_small (n d : ℕ) (hn : n < 1437) (hd : 16 ≤ d) :
    eva_k16_P 16 (n + d) ≠ 4 * eva_k16_P 16 n := by
  by_cases hD : 131 ≤ d
  · exact eva_k16_bigd 16 4 1436 131 eva_k16_n4_bigD n d (by omega) hD
  exact eva_k16_walk_sound 16 4 131 1544 16 0 eva_k16_n4_walk0 d (by omega) (by omega) n

theorem no_rep_k16_n4 (n m : ℕ) (hm : n + 16 ≤ m) :
    ∏ i ∈ Finset.Icc 1 16, (m + i) ≠ 4 * ∏ i ∈ Finset.Icc 1 16, (n + i) := by
  rw [eva_k16_P_eq, eva_k16_P_eq]
  intro h
  rcases Nat.lt_or_ge n 1437 with hn | hn
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    exact eva_k16_n4_small n d hn (by omega) h
  · exact eva_k16_n4_large n m hn (by omega) h

def eva_k16_n25_Sq (M : ℕ) : ℕ := (M ^ 4 + 204 * M ^ 3 + 14892 * M ^ 2 + 452336 * M + 4625088)

def eva_k16_n25_Eq (M : ℕ) : ℕ := (2088960 * M ^ 3 + 384299008 * M ^ 2 + 23347470336 * M + 468649119744)

theorem eva_k16_n25_Sq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k16_n25_Sq X ≤ eva_k16_n25_Sq Y := by
  simp only [eva_k16_n25_Sq]
  gcongr

theorem eva_k16_n25_Eq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k16_n25_Eq X ≤ eva_k16_n25_Eq Y := by
  simp only [eva_k16_n25_Eq]
  gcongr

theorem eva_k16_n25_A (y : ℕ) (hy : 5222380 ≤ y) : 25 * eva_k16_E y + 1 < 2 * (5 * eva_k16_S y) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have h : 25 * eva_k16_E (5222380 + u) + 2 ≤ 2 * (5 * eva_k16_S (5222380 + u)) := Nat.le.intro (by
    simp only [eva_k16_S, eva_k16_E]
    ring : 25 * eva_k16_E (5222380 + u) + 2 + (10 * u ^ 4 + 156673240 * u ^ 3 + 818216806143320 * u ^ 2 + 1424363104494745680160 * u + 47486933550694110078) = 2 * (5 * eva_k16_S (5222380 + u)))
  omega

theorem eva_k16_n25_C1 (x y : ℕ) (hy : 5222380 ≤ y) (h : eva_k16_S x = 5 * eva_k16_S y) : 1 * x < 2 * y := by
  by_contra hc
  have hc' : 2 * y ≤ 1 * x := by omega
  have e1 : 1 * eva_k16_S x = eva_k16_n25_Sq (1 * x) := by
    simp only [eva_k16_S, eva_k16_n25_Sq]
    ring
  have m1 := eva_k16_n25_Sq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : 5 * eva_k16_S (5222380 + u) + 1 ≤ eva_k16_n25_Sq (2 * (5222380 + u)) := Nat.le.intro (by
    simp only [eva_k16_S, eva_k16_n25_Sq]
    ring : 5 * eva_k16_S (5222380 + u) + 1 + (11 * u ^ 4 + 229785332 * u ^ 3 + 1800044277325188 * u ^ 2 + 6267026846472066283472 * u + 8182220707404030403160839807) = eva_k16_n25_Sq (2 * (5222380 + u)))
  rw [h] at e1
  omega

theorem eva_k16_n25_C2 (x y : ℕ) (hy : 5222380 ≤ y) (h : eva_k16_E x = 25 * eva_k16_E y) : 2 * y < 1 * x := by
  by_contra hc
  have hc' : 1 * x ≤ 2 * y := by omega
  have e1 : 1 * eva_k16_E x = eva_k16_n25_Eq (1 * x) := by
    simp only [eva_k16_E, eva_k16_n25_Eq]
    ring
  have m1 := eva_k16_n25_Eq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : eva_k16_n25_Eq (2 * (5222380 + u)) + 1 ≤ 25 * eva_k16_E (5222380 + u) := Nat.le.intro (by
    simp only [eva_k16_E, eva_k16_n25_Eq]
    ring : eva_k16_n25_Eq (2 * (5222380 + u)) + 1 + (35512320 * u ^ 3 + 556384559443968 * u ^ 2 + 2905693742150502801408 * u + 5058285664501720794845085695) = 25 * eva_k16_E (5222380 + u))
  rw [h] at e1
  omega

theorem eva_k16_n25_core (x y : ℕ) (hy : 5222380 ≤ y) (hxy : y ≤ x) (h : eva_k16_Q x = 25 * eva_k16_Q y) : False := by
  have hU := eva_k16_SQ x
  have hV0 := eva_k16_SQ y
  have hV : 1 * eva_k16_Q x + 25 * eva_k16_E y = (5 * eva_k16_S y) * (5 * eva_k16_S y) := by
    rw [h]
    nlinarith
  have hA := eva_k16_n25_A y hy
  have hB := eva_k16_Bx x (by omega)
  obtain ⟨h1, h2⟩ := eva_k16_uv _ _ _ _ _ hU hV hA hB
  have c1 := eva_k16_n25_C1 x y hy h1
  have c2 := eva_k16_n25_C2 x y hy h2
  omega

theorem eva_k16_n25_large (n m : ℕ) (hn : 2277 ≤ n) (hm : n ≤ m) (h : eva_k16_P 16 m = 25 * eva_k16_P 16 n) :
    False := by
  rw [eva_k16_PQ, eva_k16_PQ] at h
  have hy : 5222380 ≤ n * (n + 17) :=
    le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 2277 + 17 ≤ n + 17))
  have hxy : n * (n + 17) ≤ m * (m + 17) := Nat.mul_le_mul hm (by omega)
  exact eva_k16_n25_core _ _ hy hxy h

theorem eva_k16_n25_walk0 : eva_k16_walk 16 25 510 2771 16 0 = true := by
  decide +kernel

theorem eva_k16_n25_bigD : 25 * eva_k16_P 16 2276 < eva_k16_P 16 (2276 + 510) := by
  decide +kernel

theorem eva_k16_n25_small (n d : ℕ) (hn : n < 2277) (hd : 16 ≤ d) :
    eva_k16_P 16 (n + d) ≠ 25 * eva_k16_P 16 n := by
  by_cases hD : 510 ≤ d
  · exact eva_k16_bigd 16 25 2276 510 eva_k16_n25_bigD n d (by omega) hD
  exact eva_k16_walk_sound 16 25 510 2771 16 0 eva_k16_n25_walk0 d (by omega) (by omega) n

theorem no_rep_k16_n25 (n m : ℕ) (hm : n + 16 ≤ m) :
    ∏ i ∈ Finset.Icc 1 16, (m + i) ≠ 25 * ∏ i ∈ Finset.Icc 1 16, (n + i) := by
  rw [eva_k16_P_eq, eva_k16_P_eq]
  intro h
  rcases Nat.lt_or_ge n 2277 with hn | hn
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    exact eva_k16_n25_small n d hn (by omega) h
  · exact eva_k16_n25_large n m hn (by omega) h

end Bounty
