import Mathlib
import FormalConjectures.ErdosProblems.«686»
import TaskSupport

/-!
Fixed-k cases of Erdős 686 (N = 4, 25), k ≡ 0 mod 4: square completion for large n,
per-difference monotonicity certificates (kernel-checked walk) for small n.
-/

namespace Bounty

/-- `eva_k12_P k x = (x+1)(x+2)...(x+k)`, by structural recursion (kernel-friendly). -/
def eva_k12_P : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, x => eva_k12_P k x * (x + (k + 1))

theorem eva_k12_P_eq (k x : ℕ) : ∏ i ∈ Finset.Icc 1 k, (x + i) = eva_k12_P k x := by
  induction k with
  | zero => simp [eva_k12_P]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    rfl

theorem eva_k12_P_pos (k x : ℕ) : 0 < eva_k12_P k x := by
  induction k with
  | zero => simp [eva_k12_P]
  | succ k ih =>
    simp only [eva_k12_P]
    exact Nat.mul_pos ih (by omega)

/-- Cross-multiplied monotonicity of `P(n+d)/P(n)` in `n`. -/
theorem eva_k12_cross (k n n' d : ℕ) (h : n ≤ n') :
    eva_k12_P k (n' + d) * eva_k12_P k n ≤ eva_k12_P k (n + d) * eva_k12_P k n' := by
  induction k with
  | zero => simp [eva_k12_P]
  | succ k ih =>
    simp only [eva_k12_P]
    have h2 : (n' + d + (k + 1)) * (n + (k + 1)) ≤ (n + d + (k + 1)) * (n' + (k + 1)) := by
      nlinarith
    calc eva_k12_P k (n' + d) * (n' + d + (k + 1)) * (eva_k12_P k n * (n + (k + 1)))
        = (eva_k12_P k (n' + d) * eva_k12_P k n) * ((n' + d + (k + 1)) * (n + (k + 1))) := by ring
      _ ≤ (eva_k12_P k (n + d) * eva_k12_P k n') * ((n + d + (k + 1)) * (n' + (k + 1))) :=
          Nat.mul_le_mul ih h2
      _ = eva_k12_P k (n + d) * (n + d + (k + 1)) * (eva_k12_P k n' * (n' + (k + 1))) := by ring

theorem eva_k12_mono (k x d d' : ℕ) (h : d ≤ d') : eva_k12_P k (x + d) ≤ eva_k12_P k (x + d') := by
  induction k with
  | zero => simp [eva_k12_P]
  | succ k ih =>
    simp only [eva_k12_P]
    exact Nat.mul_le_mul ih (by omega)

/-- Certificate for one difference `d`: `j = 0` means `P(d) < N P(0)`;
`j = n0 + 1` means `N P(n0) < P(n0+d)` and `P(n0+1+d) < N P(n0+1)`. -/
def eva_k12_good (k N d : ℕ) : ℕ → Bool
  | 0 => Nat.blt (eva_k12_P k d) (N * eva_k12_P k 0)
  | j + 1 => Nat.blt (N * eva_k12_P k j) (eva_k12_P k (j + d)) &&
      Nat.blt (eva_k12_P k (j + 1 + d)) (N * eva_k12_P k (j + 1))

theorem eva_k12_good_sound (k N d j : ℕ) (hg : eva_k12_good k N d j = true) (n : ℕ) :
    eva_k12_P k (n + d) ≠ N * eva_k12_P k n := by
  intro heq
  cases j with
  | zero =>
    simp only [eva_k12_good, Nat.blt_eq] at hg
    have hc := eva_k12_cross k 0 n d (Nat.zero_le n)
    rw [Nat.zero_add, heq] at hc
    have h3 := Nat.mul_lt_mul_of_pos_right hg (eva_k12_P_pos k n)
    nlinarith
  | succ j =>
    simp only [eva_k12_good, Bool.and_eq_true, Nat.blt_eq] at hg
    obtain ⟨g1, g2⟩ := hg
    rcases le_or_gt n j with hn | hn
    · have hc := eva_k12_cross k n j d hn
      rw [heq] at hc
      have h3 := Nat.mul_lt_mul_of_pos_right g1 (eva_k12_P_pos k n)
      nlinarith
    · have hc := eva_k12_cross k (j + 1) n d hn
      rw [heq] at hc
      have h3 := Nat.mul_lt_mul_of_pos_right g2 (eva_k12_P_pos k n)
      nlinarith

/-- Walk over differences `d < Dend`, carrying the certificate index `j`. -/
def eva_k12_walk (k N Dend : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, j =>
    cond (Nat.ble Dend d) true
      (cond (eva_k12_good k N d j) (eva_k12_walk k N Dend f (d + 1) j) (eva_k12_walk k N Dend f d (j + 1)))

theorem eva_k12_walk_sound (k N Dend : ℕ) : ∀ (f d j : ℕ), eva_k12_walk k N Dend f d j = true →
    ∀ d', d ≤ d' → d' < Dend → ∀ n, eva_k12_P k (n + d') ≠ N * eva_k12_P k n := by
  intro f
  induction f with
  | zero => intro d j h; simp [eva_k12_walk] at h
  | succ f ih =>
    intro d j h d' h1 h2 n
    simp only [eva_k12_walk] at h
    cases hb : Nat.ble Dend d with
    | true =>
      rw [Nat.ble_eq] at hb
      omega
    | false =>
      rw [hb] at h
      cases hg : eva_k12_good k N d j with
      | true =>
        rw [hg] at h
        rcases Nat.eq_or_lt_of_le h1 with h3 | h3
        · subst h3; exact eva_k12_good_sound k N d j hg n
        · exact ih (d + 1) j h d' h3 h2 n
      | false =>
        rw [hg] at h
        exact ih d (j + 1) h d' h1 h2 n

theorem eva_k12_bigd (k N F Dend : ℕ) (hD : N * eva_k12_P k F < eva_k12_P k (F + Dend)) (n d : ℕ)
    (hn : n ≤ F) (hd : Dend ≤ d) : eva_k12_P k (n + d) ≠ N * eva_k12_P k n := by
  intro heq
  have hc := eva_k12_cross k n F d hn
  have hm := eva_k12_mono k F Dend d hd
  rw [heq] at hc
  have h3 := Nat.mul_lt_mul_of_pos_right hD (eva_k12_P_pos k n)
  have h4 := Nat.mul_le_mul_right (eva_k12_P k n) hm
  nlinarith

/-- Abstract square-bracketing step: `T + Ex = U^2`, `T + A = V^2`, `0 ≤ Ex < 2U-1`, `A < 2V-1`
force `U = V` and `Ex = A`. -/
theorem eva_k12_uv (T U V Ex A : ℕ) (hU : T + Ex = U * U) (hV : T + A = V * V)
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

def eva_k12_Q (M : ℕ) : ℕ := (M ^ 6 + 182 * M ^ 5 + 13468 * M ^ 4 + 516360 * M ^ 3 + 10752768 * M ^ 2 + 114341760 * M + 479001600)

def eva_k12_S (M : ℕ) : ℕ := (2 * M ^ 3 + 182 * M ^ 2 + 5187 * M + 44343)

def eva_k12_E (M : ℕ) : ℕ := (34749 * M ^ 2 + 2647242 * M + 50295249)

theorem eva_k12_PQ (x : ℕ) : eva_k12_P 12 x = eva_k12_Q (x * (x + 13)) := by
  simp only [eva_k12_P, eva_k12_Q]
  ring

theorem eva_k12_SQ (M : ℕ) : 4 * eva_k12_Q M + eva_k12_E M = eva_k12_S M * eva_k12_S M := by
  simp only [eva_k12_Q, eva_k12_S, eva_k12_E]
  ring

theorem eva_k12_Bx (z : ℕ) (hz : 8673 ≤ z) : eva_k12_E z + 1 < 2 * eva_k12_S z := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hz
  have h : eva_k12_E (8673 + u) + 2 ≤ 2 * eva_k12_S (8673 + u) := Nat.le.intro (by
    simp only [eva_k12_S, eva_k12_E]
    ring : eva_k12_E (8673 + u) + 2 + (4 * u ^ 3 + 69691 * u ^ 2 + 303572070 * u + 173062474) = 2 * eva_k12_S (8673 + u))
  omega

def eva_k12_n4_Sq (M : ℕ) : ℕ := (2 * M ^ 3 + 364 * M ^ 2 + 20748 * M + 354744)

def eva_k12_n4_Eq (M : ℕ) : ℕ := (34749 * M ^ 2 + 5294484 * M + 201180996)

theorem eva_k12_n4_Sq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k12_n4_Sq X ≤ eva_k12_n4_Sq Y := by
  simp only [eva_k12_n4_Sq]
  gcongr

theorem eva_k12_n4_Eq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k12_n4_Eq X ≤ eva_k12_n4_Eq Y := by
  simp only [eva_k12_n4_Eq]
  gcongr

theorem eva_k12_n4_A (y : ℕ) (hy : 17360 ≤ y) : 4 * eva_k12_E y + 1 < 2 * (2 * eva_k12_S y) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have h : 4 * eva_k12_E (17360 + u) + 2 ≤ 2 * (2 * eva_k12_S (17360 + u)) := Nat.le.intro (by
    simp only [eva_k12_S, eva_k12_E]
    ring : 4 * eva_k12_E (17360 + u) + 2 + (8 * u ^ 3 + 278372 * u ^ 2 + 2421637220 * u + 772892374) = 2 * (2 * eva_k12_S (17360 + u)))
  omega

theorem eva_k12_n4_C1 (x y : ℕ) (hy : 17360 ≤ y) (h : eva_k12_S x = 2 * eva_k12_S y) : 2 * x < 3 * y := by
  by_contra hc
  have hc' : 3 * y ≤ 2 * x := by omega
  have e1 : 8 * eva_k12_S x = eva_k12_n4_Sq (2 * x) := by
    simp only [eva_k12_S, eva_k12_n4_Sq]
    ring
  have m1 := eva_k12_n4_Sq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : 16 * eva_k12_S (17360 + u) + 1 ≤ eva_k12_n4_Sq (3 * (17360 + u)) := Nat.le.intro (by
    simp only [eva_k12_S, eva_k12_n4_Sq]
    ring : 16 * eva_k12_S (17360 + u) + 1 + (22 * u ^ 3 + 1146124 * u ^ 2 + 19903010932 * u + 115208415626375) = eva_k12_n4_Sq (3 * (17360 + u)))
  rw [h] at e1
  omega

theorem eva_k12_n4_C2 (x y : ℕ) (hy : 17360 ≤ y) (h : eva_k12_E x = 4 * eva_k12_E y) : 3 * y < 2 * x := by
  by_contra hc
  have hc' : 2 * x ≤ 3 * y := by omega
  have e1 : 4 * eva_k12_E x = eva_k12_n4_Eq (2 * x) := by
    simp only [eva_k12_E, eva_k12_n4_Eq]
    ring
  have m1 := eva_k12_n4_Eq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : eva_k12_n4_Eq (3 * (17360 + u)) + 1 ≤ 16 * eva_k12_E (17360 + u) := Nat.le.intro (by
    simp only [eva_k12_E, eva_k12_n4_Eq]
    ring : eva_k12_n4_Eq (3 * (17360 + u)) + 1 + (243243 * u ^ 2 + 8471869380 * u + 73766210366987) = 16 * eva_k12_E (17360 + u))
  rw [h] at e1
  omega

theorem eva_k12_n4_core (x y : ℕ) (hy : 17360 ≤ y) (hxy : y ≤ x) (h : eva_k12_Q x = 4 * eva_k12_Q y) : False := by
  have hU := eva_k12_SQ x
  have hV0 := eva_k12_SQ y
  have hV : 4 * eva_k12_Q x + 4 * eva_k12_E y = (2 * eva_k12_S y) * (2 * eva_k12_S y) := by
    rw [h]
    nlinarith
  have hA := eva_k12_n4_A y hy
  have hB := eva_k12_Bx x (by omega)
  obtain ⟨h1, h2⟩ := eva_k12_uv _ _ _ _ _ hU hV hA hB
  have c1 := eva_k12_n4_C1 x y hy h1
  have c2 := eva_k12_n4_C2 x y hy h2
  omega

theorem eva_k12_n4_large (n m : ℕ) (hn : 126 ≤ n) (hm : n ≤ m) (h : eva_k12_P 12 m = 4 * eva_k12_P 12 n) :
    False := by
  rw [eva_k12_PQ, eva_k12_PQ] at h
  have hy : 17360 ≤ n * (n + 13) :=
    le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 126 + 13 ≤ n + 13))
  have hxy : n * (n + 13) ≤ m * (m + 13) := Nat.mul_le_mul hm (by omega)
  exact eva_k12_n4_core _ _ hy hxy h

theorem eva_k12_n4_walk0 : eva_k12_walk 12 4 17 131 12 0 = true := by
  decide +kernel

theorem eva_k12_n4_bigD : 4 * eva_k12_P 12 125 < eva_k12_P 12 (125 + 17) := by
  decide +kernel

theorem eva_k12_n4_small (n d : ℕ) (hn : n < 126) (hd : 12 ≤ d) :
    eva_k12_P 12 (n + d) ≠ 4 * eva_k12_P 12 n := by
  by_cases hD : 17 ≤ d
  · exact eva_k12_bigd 12 4 125 17 eva_k12_n4_bigD n d (by omega) hD
  exact eva_k12_walk_sound 12 4 17 131 12 0 eva_k12_n4_walk0 d (by omega) (by omega) n

theorem no_rep_k12_n4 (n m : ℕ) (hm : n + 12 ≤ m) :
    ∏ i ∈ Finset.Icc 1 12, (m + i) ≠ 4 * ∏ i ∈ Finset.Icc 1 12, (n + i) := by
  rw [eva_k12_P_eq, eva_k12_P_eq]
  intro h
  rcases Nat.lt_or_ge n 126 with hn | hn
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    exact eva_k12_n4_small n d hn (by omega) h
  · exact eva_k12_n4_large n m hn (by omega) h

def eva_k12_n25_Sq (M : ℕ) : ℕ := (2 * M ^ 3 + 182 * M ^ 2 + 5187 * M + 44343)

def eva_k12_n25_Eq (M : ℕ) : ℕ := (34749 * M ^ 2 + 2647242 * M + 50295249)

theorem eva_k12_n25_Sq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k12_n25_Sq X ≤ eva_k12_n25_Sq Y := by
  simp only [eva_k12_n25_Sq]
  gcongr

theorem eva_k12_n25_Eq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k12_n25_Eq X ≤ eva_k12_n25_Eq Y := by
  simp only [eva_k12_n25_Eq]
  gcongr

theorem eva_k12_n25_A (y : ℕ) (hy : 43422 ≤ y) : 25 * eva_k12_E y + 1 < 2 * (5 * eva_k12_S y) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have h : 25 * eva_k12_E (43422 + u) + 2 ≤ 2 * (5 * eva_k12_S (43422 + u)) := Nat.le.intro (by
    simp only [eva_k12_S, eva_k12_E]
    ring : 25 * eva_k12_E (43422 + u) + 2 + (20 * u ^ 3 + 1738415 * u ^ 2 + 37776578040 * u + 21478387183) = 2 * (5 * eva_k12_S (43422 + u)))
  omega

theorem eva_k12_n25_C1 (x y : ℕ) (hy : 43422 ≤ y) (h : eva_k12_S x = 5 * eva_k12_S y) : 1 * x < 2 * y := by
  by_contra hc
  have hc' : 2 * y ≤ 1 * x := by omega
  have e1 : 1 * eva_k12_S x = eva_k12_n25_Sq (1 * x) := by
    simp only [eva_k12_S, eva_k12_n25_Sq]
    ring
  have m1 := eva_k12_n25_Sq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : 5 * eva_k12_S (43422 + u) + 1 ≤ eva_k12_n25_Sq (2 * (43422 + u)) := Nat.le.intro (by
    simp only [eva_k12_S, eva_k12_n25_Sq]
    ring : 5 * eva_k12_S (43422 + u) + 1 + (6 * u ^ 3 + 781414 * u ^ 2 + 33922640343 * u + 490881460502285) = eva_k12_n25_Sq (2 * (43422 + u)))
  rw [h] at e1
  omega

theorem eva_k12_n25_C2 (x y : ℕ) (hy : 43422 ≤ y) (h : eva_k12_E x = 25 * eva_k12_E y) : 2 * y < 1 * x := by
  by_contra hc
  have hc' : 1 * x ≤ 2 * y := by omega
  have e1 : 1 * eva_k12_E x = eva_k12_n25_Eq (1 * x) := by
    simp only [eva_k12_E, eva_k12_n25_Eq]
    ring
  have m1 := eva_k12_n25_Eq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : eva_k12_n25_Eq (2 * (43422 + u)) + 1 ≤ 25 * eva_k12_E (43422 + u) := Nat.le.intro (by
    simp only [eva_k12_E, eva_k12_n25_Eq]
    ring : eva_k12_n25_Eq (2 * (43422 + u)) + 1 + (729729 * u ^ 2 + 63433471842 * u + 1378527222482063) = 25 * eva_k12_E (43422 + u))
  rw [h] at e1
  omega

theorem eva_k12_n25_core (x y : ℕ) (hy : 43422 ≤ y) (hxy : y ≤ x) (h : eva_k12_Q x = 25 * eva_k12_Q y) : False := by
  have hU := eva_k12_SQ x
  have hV0 := eva_k12_SQ y
  have hV : 4 * eva_k12_Q x + 25 * eva_k12_E y = (5 * eva_k12_S y) * (5 * eva_k12_S y) := by
    rw [h]
    nlinarith
  have hA := eva_k12_n25_A y hy
  have hB := eva_k12_Bx x (by omega)
  obtain ⟨h1, h2⟩ := eva_k12_uv _ _ _ _ _ hU hV hA hB
  have c1 := eva_k12_n25_C1 x y hy h1
  have c2 := eva_k12_n25_C2 x y hy h2
  omega

theorem eva_k12_n25_large (n m : ℕ) (hn : 202 ≤ n) (hm : n ≤ m) (h : eva_k12_P 12 m = 25 * eva_k12_P 12 n) :
    False := by
  rw [eva_k12_PQ, eva_k12_PQ] at h
  have hy : 43422 ≤ n * (n + 13) :=
    le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 202 + 13 ≤ n + 13))
  have hxy : n * (n + 13) ≤ m * (m + 13) := Nat.mul_le_mul hm (by omega)
  exact eva_k12_n25_core _ _ hy hxy h

theorem eva_k12_n25_walk0 : eva_k12_walk 12 25 64 252 12 0 = true := by
  decide +kernel

theorem eva_k12_n25_bigD : 25 * eva_k12_P 12 201 < eva_k12_P 12 (201 + 64) := by
  decide +kernel

theorem eva_k12_n25_small (n d : ℕ) (hn : n < 202) (hd : 12 ≤ d) :
    eva_k12_P 12 (n + d) ≠ 25 * eva_k12_P 12 n := by
  by_cases hD : 64 ≤ d
  · exact eva_k12_bigd 12 25 201 64 eva_k12_n25_bigD n d (by omega) hD
  exact eva_k12_walk_sound 12 25 64 252 12 0 eva_k12_n25_walk0 d (by omega) (by omega) n

theorem no_rep_k12_n25 (n m : ℕ) (hm : n + 12 ≤ m) :
    ∏ i ∈ Finset.Icc 1 12, (m + i) ≠ 25 * ∏ i ∈ Finset.Icc 1 12, (n + i) := by
  rw [eva_k12_P_eq, eva_k12_P_eq]
  intro h
  rcases Nat.lt_or_ge n 202 with hn | hn
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    exact eva_k12_n25_small n d hn (by omega) h
  · exact eva_k12_n25_large n m hn (by omega) h

end Bounty
