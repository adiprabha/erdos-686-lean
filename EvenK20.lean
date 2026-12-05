import Mathlib
import FormalConjectures.ErdosProblems.«686»
import TaskSupport

/-!
Fixed-k cases of Erdős 686 (N = 4, 25), k ≡ 0 mod 4: square completion for large n,
per-difference monotonicity certificates (kernel-checked walk) for small n.
-/

namespace Bounty

/-- `eva_k20_P k x = (x+1)(x+2)...(x+k)`, by structural recursion (kernel-friendly). -/
def eva_k20_P : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, x => eva_k20_P k x * (x + (k + 1))

theorem eva_k20_P_eq (k x : ℕ) : ∏ i ∈ Finset.Icc 1 k, (x + i) = eva_k20_P k x := by
  induction k with
  | zero => simp [eva_k20_P]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    rfl

theorem eva_k20_P_pos (k x : ℕ) : 0 < eva_k20_P k x := by
  induction k with
  | zero => simp [eva_k20_P]
  | succ k ih =>
    simp only [eva_k20_P]
    exact Nat.mul_pos ih (by omega)

/-- Cross-multiplied monotonicity of `P(n+d)/P(n)` in `n`. -/
theorem eva_k20_cross (k n n' d : ℕ) (h : n ≤ n') :
    eva_k20_P k (n' + d) * eva_k20_P k n ≤ eva_k20_P k (n + d) * eva_k20_P k n' := by
  induction k with
  | zero => simp [eva_k20_P]
  | succ k ih =>
    simp only [eva_k20_P]
    have h2 : (n' + d + (k + 1)) * (n + (k + 1)) ≤ (n + d + (k + 1)) * (n' + (k + 1)) := by
      nlinarith
    calc eva_k20_P k (n' + d) * (n' + d + (k + 1)) * (eva_k20_P k n * (n + (k + 1)))
        = (eva_k20_P k (n' + d) * eva_k20_P k n) * ((n' + d + (k + 1)) * (n + (k + 1))) := by ring
      _ ≤ (eva_k20_P k (n + d) * eva_k20_P k n') * ((n + d + (k + 1)) * (n' + (k + 1))) :=
          Nat.mul_le_mul ih h2
      _ = eva_k20_P k (n + d) * (n + d + (k + 1)) * (eva_k20_P k n' * (n' + (k + 1))) := by ring

theorem eva_k20_mono (k x d d' : ℕ) (h : d ≤ d') : eva_k20_P k (x + d) ≤ eva_k20_P k (x + d') := by
  induction k with
  | zero => simp [eva_k20_P]
  | succ k ih =>
    simp only [eva_k20_P]
    exact Nat.mul_le_mul ih (by omega)

/-- Certificate for one difference `d`: `j = 0` means `P(d) < N P(0)`;
`j = n0 + 1` means `N P(n0) < P(n0+d)` and `P(n0+1+d) < N P(n0+1)`. -/
def eva_k20_good (k N d : ℕ) : ℕ → Bool
  | 0 => Nat.blt (eva_k20_P k d) (N * eva_k20_P k 0)
  | j + 1 => Nat.blt (N * eva_k20_P k j) (eva_k20_P k (j + d)) &&
      Nat.blt (eva_k20_P k (j + 1 + d)) (N * eva_k20_P k (j + 1))

theorem eva_k20_good_sound (k N d j : ℕ) (hg : eva_k20_good k N d j = true) (n : ℕ) :
    eva_k20_P k (n + d) ≠ N * eva_k20_P k n := by
  intro heq
  cases j with
  | zero =>
    simp only [eva_k20_good, Nat.blt_eq] at hg
    have hc := eva_k20_cross k 0 n d (Nat.zero_le n)
    rw [Nat.zero_add, heq] at hc
    have h3 := Nat.mul_lt_mul_of_pos_right hg (eva_k20_P_pos k n)
    nlinarith
  | succ j =>
    simp only [eva_k20_good, Bool.and_eq_true, Nat.blt_eq] at hg
    obtain ⟨g1, g2⟩ := hg
    rcases le_or_gt n j with hn | hn
    · have hc := eva_k20_cross k n j d hn
      rw [heq] at hc
      have h3 := Nat.mul_lt_mul_of_pos_right g1 (eva_k20_P_pos k n)
      nlinarith
    · have hc := eva_k20_cross k (j + 1) n d hn
      rw [heq] at hc
      have h3 := Nat.mul_lt_mul_of_pos_right g2 (eva_k20_P_pos k n)
      nlinarith

/-- Walk over differences `d < Dend`, carrying the certificate index `j`. -/
def eva_k20_walk (k N Dend : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, j =>
    cond (Nat.ble Dend d) true
      (cond (eva_k20_good k N d j) (eva_k20_walk k N Dend f (d + 1) j) (eva_k20_walk k N Dend f d (j + 1)))

theorem eva_k20_walk_sound (k N Dend : ℕ) : ∀ (f d j : ℕ), eva_k20_walk k N Dend f d j = true →
    ∀ d', d ≤ d' → d' < Dend → ∀ n, eva_k20_P k (n + d') ≠ N * eva_k20_P k n := by
  intro f
  induction f with
  | zero => intro d j h; simp [eva_k20_walk] at h
  | succ f ih =>
    intro d j h d' h1 h2 n
    simp only [eva_k20_walk] at h
    cases hb : Nat.ble Dend d with
    | true =>
      rw [Nat.ble_eq] at hb
      omega
    | false =>
      rw [hb] at h
      cases hg : eva_k20_good k N d j with
      | true =>
        rw [hg] at h
        rcases Nat.eq_or_lt_of_le h1 with h3 | h3
        · subst h3; exact eva_k20_good_sound k N d j hg n
        · exact ih (d + 1) j h d' h3 h2 n
      | false =>
        rw [hg] at h
        exact ih d (j + 1) h d' h1 h2 n

theorem eva_k20_bigd (k N F Dend : ℕ) (hD : N * eva_k20_P k F < eva_k20_P k (F + Dend)) (n d : ℕ)
    (hn : n ≤ F) (hd : Dend ≤ d) : eva_k20_P k (n + d) ≠ N * eva_k20_P k n := by
  intro heq
  have hc := eva_k20_cross k n F d hn
  have hm := eva_k20_mono k F Dend d hd
  rw [heq] at hc
  have h3 := Nat.mul_lt_mul_of_pos_right hD (eva_k20_P_pos k n)
  have h4 := Nat.mul_le_mul_right (eva_k20_P k n) hm
  nlinarith

/-- Abstract square-bracketing step: `T + Ex = U^2`, `T + A = V^2`, `0 ≤ Ex < 2U-1`, `A < 2V-1`
force `U = V` and `Ex = A`. -/
theorem eva_k20_uv (T U V Ex A : ℕ) (hU : T + Ex = U * U) (hV : T + A = V * V)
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

def eva_k20_Q (M : ℕ) : ℕ := (M ^ 10 + 770 * M ^ 9 + 262416 * M ^ 8 + 52026832 * M ^ 7 + 6630299984 * M ^ 6 + 565951366176 * M ^ 5 + 32655564647296 * M ^ 4 + 1252130803212800 * M ^ 3 + 30355901823744000 * M ^ 2 + 416807049369600000 * M + 2432902008176640000)

def eva_k20_S (M : ℕ) : ℕ := (8 * M ^ 5 + 3080 * M ^ 4 + 456764 * M ^ 3 + 32253188 * M ^ 2 + 1064138075 * M + 12600410375)

def eva_k20_E (M : ℕ) : ℕ := (50454025000 * M ^ 4 + 18147065300000 * M ^ 3 + 2418935349140625 * M ^ 2 + 141501721670656250 * M + 3064613095102680625)

theorem eva_k20_PQ (x : ℕ) : eva_k20_P 20 x = eva_k20_Q (x * (x + 21)) := by
  simp only [eva_k20_P, eva_k20_Q]
  ring

theorem eva_k20_SQ (M : ℕ) : 64 * eva_k20_Q M + eva_k20_E M = eva_k20_S M * eva_k20_S M := by
  simp only [eva_k20_Q, eva_k20_S, eva_k20_E]
  ring

theorem eva_k20_Bx (z : ℕ) (hz : 3153376538 ≤ z) : eva_k20_E z + 1 < 2 * eva_k20_S z := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hz
  have h : eva_k20_E (3153376538 + u) + 2 ≤ 2 * eva_k20_S (3153376538 + u) := Nat.le.intro (by
    simp only [eva_k20_S, eva_k20_E]
    ring : eva_k20_E (3153376538 + u) + 2 + (16 * u ^ 5 + 201816104200 * u ^ 4 + 954603279286890180888 * u ^ 3 + 2006815780329340827877969853703 * u ^ 2 + 1582061495591722233437413697396345236232 * u + 1304766212046524993152182211399556747631) = 2 * eva_k20_S (3153376538 + u))
  omega

def eva_k20_n4_Sq (M : ℕ) : ℕ := (8 * M ^ 5 + 12320 * M ^ 4 + 7308224 * M ^ 3 + 2064204032 * M ^ 2 + 272419347200 * M + 12902820224000)

def eva_k20_n4_Eq (M : ℕ) : ℕ := (50454025000 * M ^ 4 + 72588261200000 * M ^ 3 + 38702965586250000 * M ^ 2 + 9056110186922000000 * M + 784540952346286240000)

theorem eva_k20_n4_Sq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k20_n4_Sq X ≤ eva_k20_n4_Sq Y := by
  simp only [eva_k20_n4_Sq]
  gcongr

theorem eva_k20_n4_Eq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k20_n4_Eq X ≤ eva_k20_n4_Eq Y := by
  simp only [eva_k20_n4_Eq]
  gcongr

theorem eva_k20_n4_A (y : ℕ) (hy : 6306753100 ≤ y) : 4 * eva_k20_E y + 1 < 2 * (2 * eva_k20_S y) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have h : 4 * eva_k20_E (6306753100 + u) + 2 ≤ 2 * (2 * eva_k20_S (6306753100 + u)) := Nat.le.intro (by
    simp only [eva_k20_S, eva_k20_E]
    ring : 4 * eva_k20_E (6306753100 + u) + 2 + (32 * u ^ 5 + 807264408320 * u ^ 4 + 7636826073583968595056 * u ^ 3 + 32109051468331639877972339271052 * u ^ 2 + 50625965699808663298707833661987671969700 * u + 16439533846285671599331172235968858268998) = 2 * (2 * eva_k20_S (6306753100 + u)))
  omega

theorem eva_k20_n4_C1 (x y : ℕ) (hy : 6306753100 ≤ y) (h : eva_k20_S x = 2 * eva_k20_S y) : 4 * x < 5 * y := by
  by_contra hc
  have hc' : 5 * y ≤ 4 * x := by omega
  have e1 : 1024 * eva_k20_S x = eva_k20_n4_Sq (4 * x) := by
    simp only [eva_k20_S, eva_k20_n4_Sq]
    ring
  have m1 := eva_k20_n4_Sq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : 2048 * eva_k20_S (6306753100 + u) + 1 ≤ eva_k20_n4_Sq (5 * (6306753100 + u)) := Nat.le.intro (by
    simp only [eva_k20_S, eva_k20_n4_Sq]
    ring : 2048 * eva_k20_S (6306753100 + u) + 1 + (8616 * u ^ 5 + 271694924940160 * u ^ 4 + 3427025637801261558459328 * u ^ 3 + 21613404675729286189846946748722176 * u ^ 2 + 68155203819331139979367942550112497209209600 * u + 85967609034236201540060551294122302073225029266175999) = eva_k20_n4_Sq (5 * (6306753100 + u)))
  rw [h] at e1
  omega

theorem eva_k20_n4_C2 (x y : ℕ) (hy : 6306753100 ≤ y) (h : eva_k20_E x = 4 * eva_k20_E y) : 5 * y < 4 * x := by
  by_contra hc
  have hc' : 4 * x ≤ 5 * y := by omega
  have e1 : 256 * eva_k20_E x = eva_k20_n4_Eq (4 * x) := by
    simp only [eva_k20_E, eva_k20_n4_Eq]
    ring
  have m1 := eva_k20_n4_Eq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : eva_k20_n4_Eq (5 * (6306753100 + u)) + 1 ≤ 1024 * eva_k20_E (6306753100 + u) := Nat.le.intro (by
    simp only [eva_k20_E, eva_k20_n4_Eq]
    ring : eva_k20_n4_Eq (5 * (6306753100 + u)) + 1 + (20131155975000 * u ^ 4 + 507848930916721307200000 * u ^ 3 + 4804316819043039853073596323750000 * u ^ 2 + 20199760372812129998116875158238212392000000 * u + 31848725933964253274612599144200811327575416558719999) = 1024 * eva_k20_E (6306753100 + u))
  rw [h] at e1
  omega

theorem eva_k20_n4_core (x y : ℕ) (hy : 6306753100 ≤ y) (hxy : y ≤ x) (h : eva_k20_Q x = 4 * eva_k20_Q y) : False := by
  have hU := eva_k20_SQ x
  have hV0 := eva_k20_SQ y
  have hV : 64 * eva_k20_Q x + 4 * eva_k20_E y = (2 * eva_k20_S y) * (2 * eva_k20_S y) := by
    rw [h]
    nlinarith
  have hA := eva_k20_n4_A y hy
  have hB := eva_k20_Bx x (by omega)
  obtain ⟨h1, h2⟩ := eva_k20_uv _ _ _ _ _ hU hV hA hB
  have c1 := eva_k20_n4_C1 x y hy h1
  have c2 := eva_k20_n4_C2 x y hy h2
  omega

theorem eva_k20_n4_large (n m : ℕ) (hn : 79405 ≤ n) (hm : n ≤ m) (h : eva_k20_P 20 m = 4 * eva_k20_P 20 n) :
    False := by
  rw [eva_k20_PQ, eva_k20_PQ] at h
  have hy : 6306753100 ≤ n * (n + 21) :=
    le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 79405 + 21 ≤ n + 21))
  have hxy : n * (n + 21) ≤ m * (m + 21) := Nat.mul_le_mul hm (by omega)
  exact eva_k20_n4_core _ _ hy hxy h

theorem eva_k20_n4_walk0 : eva_k20_walk 20 4 1520 22655 20 0 = true := by
  decide +kernel

theorem eva_k20_n4_walk1 : eva_k20_walk 20 4 3020 22400 1520 21154 = true := by
  decide +kernel

theorem eva_k20_n4_walk2 : eva_k20_walk 20 4 4520 22400 3020 42053 = true := by
  decide +kernel

theorem eva_k20_n4_walk3 : eva_k20_walk 20 4 5700 17622 4520 62952 = true := by
  decide +kernel

theorem eva_k20_n4_bigD : 4 * eva_k20_P 20 79404 < eva_k20_P 20 (79404 + 5700) := by
  decide +kernel

theorem eva_k20_n4_small (n d : ℕ) (hn : n < 79405) (hd : 20 ≤ d) :
    eva_k20_P 20 (n + d) ≠ 4 * eva_k20_P 20 n := by
  by_cases hD : 5700 ≤ d
  · exact eva_k20_bigd 20 4 79404 5700 eva_k20_n4_bigD n d (by omega) hD
  by_cases h0 : d < 1520
  · exact eva_k20_walk_sound 20 4 1520 22655 20 0 eva_k20_n4_walk0 d (by omega) h0 n
  by_cases h1 : d < 3020
  · exact eva_k20_walk_sound 20 4 3020 22400 1520 21154 eva_k20_n4_walk1 d (by omega) h1 n
  by_cases h2 : d < 4520
  · exact eva_k20_walk_sound 20 4 4520 22400 3020 42053 eva_k20_n4_walk2 d (by omega) h2 n
  exact eva_k20_walk_sound 20 4 5700 17622 4520 62952 eva_k20_n4_walk3 d (by omega) (by omega) n

theorem no_rep_k20_n4 (n m : ℕ) (hm : n + 20 ≤ m) :
    ∏ i ∈ Finset.Icc 1 20, (m + i) ≠ 4 * ∏ i ∈ Finset.Icc 1 20, (n + i) := by
  rw [eva_k20_P_eq, eva_k20_P_eq]
  intro h
  rcases Nat.lt_or_ge n 79405 with hn | hn
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    exact eva_k20_n4_small n d hn (by omega) h
  · exact eva_k20_n4_large n m hn (by omega) h

def eva_k20_n25_Sq (M : ℕ) : ℕ := (8 * M ^ 5 + 6160 * M ^ 4 + 1827056 * M ^ 3 + 258025504 * M ^ 2 + 17026209200 * M + 403213132000)

def eva_k20_n25_Eq (M : ℕ) : ℕ := (50454025000 * M ^ 4 + 36294130600000 * M ^ 3 + 9675741396562500 * M ^ 2 + 1132013773365250000 * M + 49033809521642890000)

theorem eva_k20_n25_Sq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k20_n25_Sq X ≤ eva_k20_n25_Sq Y := by
  simp only [eva_k20_n25_Sq]
  gcongr

theorem eva_k20_n25_Eq_mono (X Y : ℕ) (h : X ≤ Y) : eva_k20_n25_Eq X ≤ eva_k20_n25_Eq Y := by
  simp only [eva_k20_n25_Eq]
  gcongr

theorem eva_k20_n25_A (y : ℕ) (hy : 15766882788 ≤ y) : 25 * eva_k20_E y + 1 < 2 * (5 * eva_k20_S y) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have h : 25 * eva_k20_E (15766882788 + u) + 2 ≤ 2 * (5 * eva_k20_S (15766882788 + u)) := Nat.le.intro (by
    simp only [eva_k20_S, eva_k20_E]
    ring : 25 * eva_k20_E (15766882788 + u) + 2 + (80 * u ^ 5 + 5045402521000 * u ^ 4 + 119325405933445683904440 * u ^ 3 + 1254259799863177512330749683706015 * u ^ 2 + 4943941841377666834472926205015713598493660 * u + 4077394087446717101045897120777306167063163) = 2 * (5 * eva_k20_S (15766882788 + u)))
  omega

theorem eva_k20_n25_C1 (x y : ℕ) (hy : 15766882788 ≤ y) (h : eva_k20_S x = 5 * eva_k20_S y) : 2 * x < 3 * y := by
  by_contra hc
  have hc' : 3 * y ≤ 2 * x := by omega
  have e1 : 32 * eva_k20_S x = eva_k20_n25_Sq (2 * x) := by
    simp only [eva_k20_S, eva_k20_n25_Sq]
    ring
  have m1 := eva_k20_n25_Sq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : 160 * eva_k20_S (15766882788 + u) + 1 ≤ eva_k20_n25_Sq (3 * (15766882788 + u)) := Nat.le.intro (by
    simp only [eva_k20_S, eva_k20_n25_Sq]
    ring : 160 * eva_k20_S (15766882788 + u) + 1 + (664 * u ^ 5 + 52346050862320 * u ^ 4 + 1650668096916019503692752 * u ^ 3 + 26025890409028588429182665978226784 * u ^ 2 + 205173581790388057227563453537736336463578160 * u + 646989563132772602034309052662013081807976436567229759) = eva_k20_n25_Sq (3 * (15766882788 + u)))
  rw [h] at e1
  omega

theorem eva_k20_n25_C2 (x y : ℕ) (hy : 15766882788 ≤ y) (h : eva_k20_E x = 25 * eva_k20_E y) : 3 * y < 2 * x := by
  by_contra hc
  have hc' : 2 * x ≤ 3 * y := by omega
  have e1 : 16 * eva_k20_E x = eva_k20_n25_Eq (2 * x) := by
    simp only [eva_k20_E, eva_k20_n25_Eq]
    ring
  have m1 := eva_k20_n25_Eq_mono _ _ hc'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
  have c1 : eva_k20_n25_Eq (3 * (15766882788 + u)) + 1 ≤ 400 * eva_k20_E (15766882788 + u) := Nat.le.intro (by
    simp only [eva_k20_E, eva_k20_n25_Eq]
    ring : eva_k20_n25_Eq (3 * (15766882788 + u)) + 1 + (16094833975000 * u ^ 4 + 1015061449383465083000000 * u ^ 3 + 24006532491067390268655391464787500 * u ^ 2 + 252338790849545577244636886896601108970650000 * u + 994649040700227185739263758263009369098271957022559999) = 400 * eva_k20_E (15766882788 + u))
  rw [h] at e1
  omega

theorem eva_k20_n25_core (x y : ℕ) (hy : 15766882788 ≤ y) (hxy : y ≤ x) (h : eva_k20_Q x = 25 * eva_k20_Q y) : False := by
  have hU := eva_k20_SQ x
  have hV0 := eva_k20_SQ y
  have hV : 64 * eva_k20_Q x + 25 * eva_k20_E y = (5 * eva_k20_S y) * (5 * eva_k20_S y) := by
    rw [h]
    nlinarith
  have hA := eva_k20_n25_A y hy
  have hB := eva_k20_Bx x (by omega)
  obtain ⟨h1, h2⟩ := eva_k20_uv _ _ _ _ _ hU hV hA hB
  have c1 := eva_k20_n25_C1 x y hy h1
  have c2 := eva_k20_n25_C2 x y hy h2
  omega

theorem eva_k20_n25_large (n m : ℕ) (hn : 125556 ≤ n) (hm : n ≤ m) (h : eva_k20_P 20 m = 25 * eva_k20_P 20 n) :
    False := by
  rw [eva_k20_PQ, eva_k20_PQ] at h
  have hy : 15766882788 ≤ n * (n + 21) :=
    le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 125556 + 21 ≤ n + 21))
  have hxy : n * (n + 21) ≤ m * (m + 21) := Nat.mul_le_mul hm (by omega)
  exact eva_k20_n25_core _ _ hy hxy h

theorem eva_k20_n25_walk0 : eva_k20_walk 20 25 1520 10190 20 0 = true := by
  decide +kernel

theorem eva_k20_n25_walk1 : eva_k20_walk 20 25 3020 10091 1520 8689 = true := by
  decide +kernel

theorem eva_k20_n25_walk2 : eva_k20_walk 20 25 4520 10091 3020 17279 = true := by
  decide +kernel

theorem eva_k20_n25_walk3 : eva_k20_walk 20 25 6020 10091 4520 25869 = true := by
  decide +kernel

theorem eva_k20_n25_walk4 : eva_k20_walk 20 25 7520 10091 6020 34459 = true := by
  decide +kernel

theorem eva_k20_n25_walk5 : eva_k20_walk 20 25 9020 10092 7520 43049 = true := by
  decide +kernel

theorem eva_k20_n25_walk6 : eva_k20_walk 20 25 10520 10091 9020 51640 = true := by
  decide +kernel

theorem eva_k20_n25_walk7 : eva_k20_walk 20 25 12020 10091 10520 60230 = true := by
  decide +kernel

theorem eva_k20_n25_walk8 : eva_k20_walk 20 25 13520 10091 12020 68820 = true := by
  decide +kernel

theorem eva_k20_n25_walk9 : eva_k20_walk 20 25 15020 10091 13520 77410 = true := by
  decide +kernel

theorem eva_k20_n25_walk10 : eva_k20_walk 20 25 16520 10091 15020 86000 = true := by
  decide +kernel

theorem eva_k20_n25_walk11 : eva_k20_walk 20 25 18020 10091 16520 94590 = true := by
  decide +kernel

theorem eva_k20_n25_walk12 : eva_k20_walk 20 25 19520 10092 18020 103180 = true := by
  decide +kernel

theorem eva_k20_n25_walk13 : eva_k20_walk 20 25 21020 10091 19520 111771 = true := by
  decide +kernel

theorem eva_k20_n25_walk14 : eva_k20_walk 20 25 21927 6102 21020 120361 = true := by
  decide +kernel

theorem eva_k20_n25_bigD : 25 * eva_k20_P 20 125555 < eva_k20_P 20 (125555 + 21927) := by
  decide +kernel

theorem eva_k20_n25_small (n d : ℕ) (hn : n < 125556) (hd : 20 ≤ d) :
    eva_k20_P 20 (n + d) ≠ 25 * eva_k20_P 20 n := by
  by_cases hD : 21927 ≤ d
  · exact eva_k20_bigd 20 25 125555 21927 eva_k20_n25_bigD n d (by omega) hD
  by_cases h0 : d < 1520
  · exact eva_k20_walk_sound 20 25 1520 10190 20 0 eva_k20_n25_walk0 d (by omega) h0 n
  by_cases h1 : d < 3020
  · exact eva_k20_walk_sound 20 25 3020 10091 1520 8689 eva_k20_n25_walk1 d (by omega) h1 n
  by_cases h2 : d < 4520
  · exact eva_k20_walk_sound 20 25 4520 10091 3020 17279 eva_k20_n25_walk2 d (by omega) h2 n
  by_cases h3 : d < 6020
  · exact eva_k20_walk_sound 20 25 6020 10091 4520 25869 eva_k20_n25_walk3 d (by omega) h3 n
  by_cases h4 : d < 7520
  · exact eva_k20_walk_sound 20 25 7520 10091 6020 34459 eva_k20_n25_walk4 d (by omega) h4 n
  by_cases h5 : d < 9020
  · exact eva_k20_walk_sound 20 25 9020 10092 7520 43049 eva_k20_n25_walk5 d (by omega) h5 n
  by_cases h6 : d < 10520
  · exact eva_k20_walk_sound 20 25 10520 10091 9020 51640 eva_k20_n25_walk6 d (by omega) h6 n
  by_cases h7 : d < 12020
  · exact eva_k20_walk_sound 20 25 12020 10091 10520 60230 eva_k20_n25_walk7 d (by omega) h7 n
  by_cases h8 : d < 13520
  · exact eva_k20_walk_sound 20 25 13520 10091 12020 68820 eva_k20_n25_walk8 d (by omega) h8 n
  by_cases h9 : d < 15020
  · exact eva_k20_walk_sound 20 25 15020 10091 13520 77410 eva_k20_n25_walk9 d (by omega) h9 n
  by_cases h10 : d < 16520
  · exact eva_k20_walk_sound 20 25 16520 10091 15020 86000 eva_k20_n25_walk10 d (by omega) h10 n
  by_cases h11 : d < 18020
  · exact eva_k20_walk_sound 20 25 18020 10091 16520 94590 eva_k20_n25_walk11 d (by omega) h11 n
  by_cases h12 : d < 19520
  · exact eva_k20_walk_sound 20 25 19520 10092 18020 103180 eva_k20_n25_walk12 d (by omega) h12 n
  by_cases h13 : d < 21020
  · exact eva_k20_walk_sound 20 25 21020 10091 19520 111771 eva_k20_n25_walk13 d (by omega) h13 n
  exact eva_k20_walk_sound 20 25 21927 6102 21020 120361 eva_k20_n25_walk14 d (by omega) (by omega) n

theorem no_rep_k20_n25 (n m : ℕ) (hm : n + 20 ≤ m) :
    ∏ i ∈ Finset.Icc 1 20, (m + i) ≠ 25 * ∏ i ∈ Finset.Icc 1 20, (n + i) := by
  rw [eva_k20_P_eq, eva_k20_P_eq]
  intro h
  rcases Nat.lt_or_ge n 125556 with hn | hn
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    exact eva_k20_n25_small n d hn (by omega) h
  · exact eva_k20_n25_large n m hn (by omega) h

end Bounty
