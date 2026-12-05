import Mathlib
import FormalConjectures.ErdosProblems.«686»

/-! Standalone copy of `lean/work/l3/K3N4.lean` that builds inside a plain checkout of
google-deepmind/formal-conjectures (tested at `main` commit 3c015386985e74819d9e30929dda3ed181f2d08e,
Lean v4.33.1) without the bounty's `TaskSupport` import. The only change: the final statement is written
`type_of% @Erdos686.erdos_686.variants.four_three` (Lean core: the type of that constant) instead of
`fcTypeOfName% "Erdos686.erdos_686.variants.four_three"` (defined in `TaskSupport`). Build instructions:
`lean/standalone/check-fcmain.sh`. -/

/-! Basic infrastructure for k = 3: the ring ℤ[θ], θ³ = d, as triples,
the reduction of `X³ - X = N (Y³ - Y)` to a norm equation, and Skolem's uniqueness lemma. -/

namespace Bounty

structure Z3 (d : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace Z3

variable {d : ℤ}

theorem ext' {x y : Z3 d} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

instance : Add (Z3 d) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg (Z3 d) := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Zero (Z3 d) := ⟨⟨0, 0, 0⟩⟩
instance : One (Z3 d) := ⟨⟨1, 0, 0⟩⟩
instance : Mul (Z3 d) := ⟨fun x y =>
  ⟨x.a * y.a + d * (x.b * y.c + x.c * y.b), x.a * y.b + x.b * y.a + d * x.c * y.c,
    x.a * y.c + x.b * y.b + x.c * y.a⟩⟩
instance : NatCast (Z3 d) := ⟨fun n => ⟨n, 0, 0⟩⟩
instance : IntCast (Z3 d) := ⟨fun n => ⟨n, 0, 0⟩⟩

theorem add_a (x y : Z3 d) : (x + y).a = x.a + y.a := rfl
theorem add_b (x y : Z3 d) : (x + y).b = x.b + y.b := rfl
theorem add_c (x y : Z3 d) : (x + y).c = x.c + y.c := rfl
theorem neg_a (x : Z3 d) : (-x).a = -x.a := rfl
theorem neg_b (x : Z3 d) : (-x).b = -x.b := rfl
theorem neg_c (x : Z3 d) : (-x).c = -x.c := rfl
theorem zero_a : (0 : Z3 d).a = 0 := rfl
theorem zero_b : (0 : Z3 d).b = 0 := rfl
theorem zero_c : (0 : Z3 d).c = 0 := rfl
theorem one_a : (1 : Z3 d).a = 1 := rfl
theorem one_b : (1 : Z3 d).b = 0 := rfl
theorem one_c : (1 : Z3 d).c = 0 := rfl
theorem mul_a (x y : Z3 d) : (x * y).a = x.a * y.a + d * (x.b * y.c + x.c * y.b) := rfl
theorem mul_b (x y : Z3 d) : (x * y).b = x.a * y.b + x.b * y.a + d * x.c * y.c := rfl
theorem mul_c (x y : Z3 d) : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl
theorem natCast_a (n : ℕ) : (n : Z3 d).a = n := rfl
theorem natCast_b (n : ℕ) : (n : Z3 d).b = 0 := rfl
theorem natCast_c (n : ℕ) : (n : Z3 d).c = 0 := rfl
theorem intCast_a (n : ℤ) : (n : Z3 d).a = n := rfl
theorem intCast_b (n : ℤ) : (n : Z3 d).b = 0 := rfl
theorem intCast_c (n : ℤ) : (n : Z3 d).c = 0 := rfl

instance instCommRing : CommRing (Z3 d) where
  add_assoc x y z := ext' (by simp only [add_a]; ring) (by simp only [add_b]; ring)
    (by simp only [add_c]; ring)
  zero_add x := ext' (by simp only [add_a, zero_a]; ring) (by simp only [add_b, zero_b]; ring)
    (by simp only [add_c, zero_c]; ring)
  add_zero x := ext' (by simp only [add_a, zero_a]; ring) (by simp only [add_b, zero_b]; ring)
    (by simp only [add_c, zero_c]; ring)
  add_comm x y := ext' (by simp only [add_a]; ring) (by simp only [add_b]; ring)
    (by simp only [add_c]; ring)
  neg_add_cancel x := ext' (by simp only [add_a, neg_a, zero_a]; ring)
    (by simp only [add_b, neg_b, zero_b]; ring) (by simp only [add_c, neg_c, zero_c]; ring)
  mul_assoc x y z := ext' (by simp only [mul_a, mul_b, mul_c]; ring)
    (by simp only [mul_a, mul_b, mul_c]; ring) (by simp only [mul_a, mul_b, mul_c]; ring)
  one_mul x := ext' (by simp only [mul_a, one_a, one_b, one_c]; ring)
    (by simp only [mul_b, one_a, one_b, one_c]; ring) (by simp only [mul_c, one_a, one_b, one_c]; ring)
  mul_one x := ext' (by simp only [mul_a, one_a, one_b, one_c]; ring)
    (by simp only [mul_b, one_a, one_b, one_c]; ring) (by simp only [mul_c, one_a, one_b, one_c]; ring)
  zero_mul x := ext' (by simp only [mul_a, zero_a, zero_b, zero_c]; ring)
    (by simp only [mul_b, zero_a, zero_b, zero_c]; ring)
    (by simp only [mul_c, zero_a, zero_b, zero_c]; ring)
  mul_zero x := ext' (by simp only [mul_a, zero_a, zero_b, zero_c]; ring)
    (by simp only [mul_b, zero_a, zero_b, zero_c]; ring)
    (by simp only [mul_c, zero_a, zero_b, zero_c]; ring)
  left_distrib x y z := ext' (by simp only [mul_a, add_a, add_b, add_c]; ring)
    (by simp only [mul_b, add_a, add_b, add_c]; ring) (by simp only [mul_c, add_a, add_b, add_c]; ring)
  right_distrib x y z := ext' (by simp only [mul_a, add_a, add_b, add_c]; ring)
    (by simp only [mul_b, add_a, add_b, add_c]; ring) (by simp only [mul_c, add_a, add_b, add_c]; ring)
  mul_comm x y := ext' (by simp only [mul_a]; ring) (by simp only [mul_b]; ring)
    (by simp only [mul_c]; ring)
  natCast_zero := ext' (by simp only [natCast_a, zero_a]; simp) rfl rfl
  natCast_succ n := ext' (by simp only [natCast_a, add_a, one_a]; push_cast; ring)
    (by simp only [natCast_b, add_b, one_b]; ring) (by simp only [natCast_c, add_c, one_c]; ring)
  intCast_ofNat n := ext' (by simp only [intCast_a, natCast_a]) rfl rfl
  intCast_negSucc n := ext' (by simp only [intCast_a, neg_a, natCast_a]; rw [Int.negSucc_eq]; push_cast; ring)
    (by simp only [intCast_b, neg_b, natCast_b]; ring) (by simp only [intCast_c, neg_c, natCast_c]; ring)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem sub_b (x y : Z3 d) : (x - y).b = x.b - y.b := by
  rw [sub_eq_add_neg, add_b, neg_b]; ring

theorem intCast_mul_b (n : ℤ) (x : Z3 d) : ((n : Z3 d) * x).b = n * x.b := by
  rw [mul_b, intCast_a, intCast_b, intCast_c]; ring

/-- The norm form. -/
def nm (x : Z3 d) : ℤ := x.a ^ 3 + d * x.b ^ 3 + d ^ 2 * x.c ^ 3 - 3 * d * x.a * x.b * x.c

theorem nm_mul (x y : Z3 d) : nm (x * y) = nm x * nm y := by
  simp only [nm, mul_a, mul_b, mul_c]; ring

end Z3

open Z3

/- ## Claim 2: reduction to a norm equation -/

theorem k3_reduce (N X Y : ℤ) (hN : 2 ≤ N) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (h : X ^ 3 - X = N * (Y ^ 3 - Y)) :
    ∃ D u v : ℤ, 0 < D ∧ X = D * v ∧ Y = D * u ∧ 0 < u ∧ 0 < v ∧ IsCoprime u v ∧
      D ^ 2 * (v ^ 3 - N * u ^ 3) = v - N * u ∧ (v ^ 3 - N * u ^ 3) ∣ N ^ 3 - N ∧
      v ^ 3 - N * u ^ 3 ≠ 0 := by
  set D : ℤ := (Int.gcd X Y : ℤ) with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]; exact_mod_cast Int.gcd_pos_of_ne_zero_left Y (by omega)
  obtain ⟨v, hv⟩ := Int.gcd_dvd_left (a := X) (b := Y)
  obtain ⟨u, hu⟩ := Int.gcd_dvd_right (a := X) (b := Y)
  rw [← hDdef] at hv hu
  have hu0 : 0 < u := by
    by_contra hc; push Not at hc; nlinarith
  have hv0 : 0 < v := by
    by_contra hc; push Not at hc; nlinarith
  have hcop : IsCoprime u v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Int.gcd_div_gcd_div_gcd (i := X) (j := Y) (Int.gcd_pos_of_ne_zero_left Y (by omega))
    have e1 : X / (X.gcd Y : ℤ) = v := by
      rw [← hDdef, hv]; exact Int.mul_ediv_cancel_left v (ne_of_gt hDpos)
    have e2 : Y / (X.gcd Y : ℤ) = u := by
      rw [← hDdef, hu]; exact Int.mul_ediv_cancel_left u (ne_of_gt hDpos)
    rw [e1, e2] at this
    rw [Int.gcd_comm]; exact this
  have hkey : D ^ 2 * (v ^ 3 - N * u ^ 3) = v - N * u := by
    have h' : D * (D ^ 2 * (v ^ 3 - N * u ^ 3) - (v - N * u)) = 0 := by
      rw [hv, hu] at h; linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · omega
    · linarith
  set c := v ^ 3 - N * u ^ 3 with hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hkey
    have hv' : v = N * u := by linarith
    have : (N ^ 3 - N) * u ^ 3 = 0 := by
      have h0' : v ^ 3 - N * u ^ 3 = 0 := h0
      rw [hv'] at h0'; linear_combination h0'
    rcases mul_eq_zero.mp this with h1 | h1
    · have e3 : N ^ 3 - N = N * ((N - 1) * (N + 1)) := by ring
      rw [e3] at h1
      have : 0 < N * ((N - 1) * (N + 1)) :=
        mul_pos (by omega) (mul_pos (by omega) (by omega))
      omega
    · have : u = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h1
      omega
  refine ⟨D, u, v, hDpos, hv, hu, hu0, hv0, hcop, hkey, ?_, hc0⟩
  have hdvd1 : c ∣ v - N * u := ⟨D ^ 2, by rw [← hkey]; ring⟩
  have hdvd2 : c ∣ (N ^ 3 - N) * u ^ 3 := by
    have : (N ^ 3 - N) * u ^ 3 = c - (v - N * u) * (v ^ 2 + N * u * v + N ^ 2 * u ^ 2) := by
      rw [hc]; ring
    rw [this]; exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left hdvd1 _)
  have hcop2 : IsCoprime c (u ^ 3) := by
    have h1 : IsCoprime (v ^ 3) u := (hcop.symm.pow_left (m := 3))
    have h2 : IsCoprime (v ^ 3 + u * (-(N * u ^ 2))) u := h1.add_mul_left_left _
    have h3 : v ^ 3 + u * (-(N * u ^ 2)) = c := by rw [hc]; ring
    rw [h3] at h2
    exact h2.pow_right
  exact hcop2.dvd_of_dvd_mul_right hdvd2

/- ## Claim 4: Skolem's uniqueness lemma -/

section Skolem

variable {R : Type*} [CommRing R]

theorem one_add_pow_expand (y : R) (n : ℕ) :
    ∃ z : R, (1 + y) ^ n = 1 + (n : R) * y + ((n.choose 2 : ℕ) : R) * y ^ 2 + y ^ 3 * z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(n.choose 2 : R) + z + y * z, ?_⟩
    rw [pow_succ, hz, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast; ring

theorem one_add_pow_lin (y : R) (n : ℕ) : ∃ z : R, (1 + y) ^ n = 1 + (n : R) * y + y ^ 2 * z := by
  obtain ⟨z, hz⟩ := one_add_pow_expand y n
  exact ⟨(n.choose 2 : R) + y * z, by rw [hz]; ring⟩

/-- `(1 + p^(e+1) x)^p = 1 + p^(e+2) (x + p w)` for odd `p`. -/
theorem pow_p_step (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (e : ℕ) (x : R) :
    ∃ w : R, (1 + ((p : R) ^ (e + 1)) * x) ^ p = 1 + ((p : R) ^ (e + 2)) * (x + (p : R) * w) := by
  obtain ⟨z, hz⟩ := one_add_pow_expand (((p : R) ^ (e + 1)) * x) p
  obtain ⟨q, hq⟩ : 2 ∣ p - 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
  have hch : p.choose 2 = p * q := by
    rw [Nat.choose_two_right]
    have : p * (p - 1) = 2 * (p * q) := by rw [hq]; ring
    rw [this]; simp
  refine ⟨(q : R) * (p : R) ^ e * x ^ 2 + (p : R) ^ (2 * e) * x ^ 3 * z, ?_⟩
  rw [hz, hch]; push_cast; ring

theorem pow_p_pow (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (η : R) (e : ℕ) :
    ∃ w : R, (1 + (p : R) * η) ^ (p ^ e) = 1 + ((p : R) ^ (e + 1)) * (η + (p : R) * w) := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨w', hw'⟩ := pow_p_step p hp hp3 e (η + (p : R) * w)
    refine ⟨w + w', ?_⟩
    rw [pow_succ, pow_mul, hw, hw']; ring

end Skolem

/-- Skolem's uniqueness lemma in `ℤ[θ]`: if `p ∤ coef₁(δ η)` then the θ-coefficient of
`δ (1 + p η)^h` differs from that of `δ` for every `h ≥ 1`. -/
theorem skolem_unique (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (δ η : Z3 d)
    (hη : ¬ (p : ℤ) ∣ (δ * η).b) (h : ℕ) (hh : 1 ≤ h) :
    (δ * (1 + (p : Z3 d) * η) ^ h).b ≠ δ.b := by
  obtain ⟨e, h', hh', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := h) (by omega) p hp.one_lt.ne'
  obtain ⟨w, hw⟩ := pow_p_pow p hp hp3 η e
  obtain ⟨z, hz⟩ := one_add_pow_lin (((p : Z3 d) ^ (e + 1)) * (η + (p : Z3 d) * w)) h'
  intro heq
  rw [pow_mul, hw, hz] at heq
  set P : ℤ := (p : ℤ) ^ (e + 1) with hP
  have expand : δ * (1 + (h' : Z3 d) * ((p : Z3 d) ^ (e + 1) * (η + (p : Z3 d) * w)) +
      ((p : Z3 d) ^ (e + 1) * (η + (p : Z3 d) * w)) ^ 2 * z) =
      δ + ((h' * P : ℤ) : Z3 d) * (δ * η) + ((h' * P * p : ℤ) : Z3 d) * (δ * w) +
        ((P * P : ℤ) : Z3 d) * (δ * (η + ((p : ℤ) : Z3 d) * w) ^ 2 * z) := by
    rw [hP]; push_cast; ring
  rw [expand, add_b, add_b, add_b, intCast_mul_b, intCast_mul_b, intCast_mul_b] at heq
  have hPpos : P ≠ 0 := by rw [hP]; exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key : (h' : ℤ) * (δ * η).b =
      -(P * (δ * (η + ((p : ℤ) : Z3 d) * w) ^ 2 * z).b + p * (h' * (δ * w).b)) := by
    have : P * ((h' : ℤ) * (δ * η).b +
        (P * (δ * (η + ((p : ℤ) : Z3 d) * w) ^ 2 * z).b + p * (h' * (δ * w).b))) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hPpos
    · linarith
  have hdvd : (p : ℤ) ∣ (h' : ℤ) * (δ * η).b := by
    rw [key]; apply dvd_neg.mpr
    apply dvd_add
    · rw [hP]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    · exact dvd_mul_right _ _
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpp.dvd_or_dvd hdvd with h1 | h1
  · exact hh' (Int.natCast_dvd_natCast.mp h1)
  · exact hη h1


namespace Z3

variable {d : ℤ}

/-- Powers by structural recursion (for kernel evaluation). -/
def pw (e : Z3 d) : ℕ → Z3 d
  | 0 => 1
  | n + 1 => pw e n * e

theorem pw_eq (e : Z3 d) (n : ℕ) : pw e n = e ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw, ih, pow_succ]

theorem natCast_mul_b (n : ℕ) (x : Z3 d) : ((n : Z3 d) * x).b = n * x.b := by
  rw [mul_b, natCast_a, natCast_b, natCast_c]; ring

end Z3

open Z3

variable {d : ℤ}

theorem mul_pow_cong (p : ℕ) (η x : Z3 d) (t : ℕ) :
    ∃ y : Z3 d, x * (1 + (p : Z3 d) * η) ^ t = x + (p : Z3 d) * y := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨x * η + y * (1 + (p : Z3 d) * η), by rw [pow_succ, ← mul_assoc, hy]; ring⟩

theorem dvd_b_pow_iff (p : ℕ) (η x : Z3 d) (t : ℕ) :
    (p : ℤ) ∣ (x * (1 + (p : Z3 d) * η) ^ t).b ↔ (p : ℤ) ∣ x.b := by
  obtain ⟨y, hy⟩ := mul_pow_cong p η x t
  rw [hy, add_b, natCast_mul_b]
  exact (dvd_add_left (dvd_mul_right _ _))

theorem orbit_zero_unique (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (η δ : Z3 d)
    (hη : ¬ (p : ℤ) ∣ (δ * η).b) (h0 : δ.b = 0) (h : ℕ)
    (hz : (δ * (1 + (p : Z3 d) * η) ^ h).b = 0) : h = 0 := by
  by_contra hne
  exact skolem_unique p hp hp3 δ η hη h (by omega) (by rw [hz, h0])

/-- A residue `r` mod `L` is good: either the θ-coefficient is nonzero mod `p` on the whole
class, or the class contains an exhibited zero and Skolem's lemma applies. -/
def good (β e e' η : Z3 d) (p L : ℕ) (Z Z' : List ℕ) (r : ℕ) : Bool :=
  ((β * pw e r).b % (p : ℤ) != 0) ||
    (((β * pw e r * η).b % (p : ℤ) != 0) &&
      (Z.any (fun k0 => k0 % L == r && (β * pw e k0).b == 0) ||
       Z'.any (fun j => decide (0 < j) && (j + r) % L == 0 && (β * pw e' j).b == 0)))

theorem good_sound (β e e' η : Z3 d) (p L : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hL : 0 < L)
    (hee : e' * e = 1) (hμ : pw e L = 1 + (p : Z3 d) * η) (Z Z' : List ℕ) (k : ℕ)
    (hk : (β * pw e k).b = 0) (hg : good β e e' η p L Z Z' (k % L) = true) : k ∈ Z := by
  have hpowL : ∀ n, e ^ (L * n) = (1 + (p : Z3 d) * η) ^ n := by
    intro n; rw [pow_mul, ← pw_eq e L, hμ]
  have hxk : ∀ r t, β * pw e (r + L * t) = (β * pw e r) * (1 + (p : Z3 d) * η) ^ t := by
    intro r t; rw [pw_eq, pw_eq, pow_add, hpowL]; ring
  have hkrt : k = k % L + L * (k / L) := (Nat.mod_add_div k L).symm
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hg
  rcases hg with hA | ⟨hB, ⟨k0, hk0Z, hk0r, hk0z⟩ | ⟨j, hjZ, ⟨hj0, hjr⟩, hjz⟩⟩
  · exfalso
    apply hA
    apply Int.emod_eq_zero_of_dvd
    rw [← dvd_b_pow_iff p η _ (k / L), ← hxk, ← hkrt, hk]
    exact dvd_zero _
  · have hBd : ¬ (p : ℤ) ∣ (β * pw e (k % L) * η).b := fun h => hB (Int.emod_eq_zero_of_dvd h)
    have hk0 : k0 = k % L + L * (k0 / L) := by rw [← hk0r]; exact (Nat.mod_add_div k0 L).symm
    rcases lt_trichotomy (k / L) (k0 / L) with hlt | heq | hgt
    · exfalso
      have := orbit_zero_unique p hp hp3 η ((β * pw e (k % L)) * (1 + (p : Z3 d) * η) ^ (k / L))
        (by
          rw [show (β * pw e (k % L)) * (1 + (p : Z3 d) * η) ^ (k / L) * η =
            (β * pw e (k % L) * η) * (1 + (p : Z3 d) * η) ^ (k / L) by ring, dvd_b_pow_iff]
          exact hBd)
        (by rw [← hxk, ← hkrt, hk]) (k0 / L - k / L)
        (by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, ← hxk, ← hk0, hk0z])
      omega
    · rw [hkrt, heq, ← hk0]; exact hk0Z
    · exfalso
      have := orbit_zero_unique p hp hp3 η ((β * pw e (k % L)) * (1 + (p : Z3 d) * η) ^ (k0 / L))
        (by
          rw [show (β * pw e (k % L)) * (1 + (p : Z3 d) * η) ^ (k0 / L) * η =
            (β * pw e (k % L) * η) * (1 + (p : Z3 d) * η) ^ (k0 / L) by ring, dvd_b_pow_iff]
          exact hBd)
        (by rw [← hxk, ← hk0, hk0z]) (k / L - k0 / L)
        (by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le, ← hxk, ← hkrt, hk])
      omega
  · exfalso
    have hBd : ¬ (p : ℤ) ∣ (β * pw e (k % L) * η).b := fun h => hB (Int.emod_eq_zero_of_dvd h)
    have hs : j + k % L = L * ((j + k % L) / L) := by
      have := Nat.mod_add_div (j + k % L) L; rw [hjr] at this; omega
    have hδ : (β * pw e' j) * (1 + (p : Z3 d) * η) ^ ((j + k % L) / L) = β * pw e (k % L) := by
      rw [← hpowL, ← hs, pw_eq, pw_eq, pow_add]
      calc β * e' ^ j * (e ^ j * e ^ (k % L)) = β * (e' * e) ^ j * e ^ (k % L) := by ring
        _ = β * e ^ (k % L) := by rw [hee, one_pow, mul_one]
    have h1 := orbit_zero_unique p hp hp3 η (β * pw e' j)
      (by
        intro hd
        apply hBd
        rw [← hδ, show β * pw e' j * (1 + (p : Z3 d) * η) ^ ((j + k % L) / L) * η =
          (β * pw e' j * η) * (1 + (p : Z3 d) * η) ^ ((j + k % L) / L) by ring, dvd_b_pow_iff]
        exact hd)
      hjz ((j + k % L) / L + k / L)
      (by rw [pow_add, ← mul_assoc, hδ, ← hxk, ← hkrt, hk])
    obtain ⟨h3, -⟩ := Nat.add_eq_zero_iff.mp h1
    rw [h3, mul_zero] at hs
    omega

theorem zeros_of_cover1 (β e e' η : Z3 d) (p L : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hL : 0 < L)
    (hee : e' * e = 1) (hμ : pw e L = 1 + (p : Z3 d) * η) (Z Z' : List ℕ)
    (hc : ∀ r < L, good β e e' η p L Z Z' r = true) :
    ∀ k, (β * pw e k).b = 0 → k ∈ Z := fun k hk =>
  good_sound β e e' η p L hp hp3 hL hee hμ Z Z' k hk (hc _ (Nat.mod_lt _ hL))

theorem zeros_of_cover2 (β e e' η₁ η₂ : Z3 d) (p₁ L₁ p₂ L₂ l : ℕ) (hp₁ : p₁.Prime)
    (hp₁3 : 3 ≤ p₁) (hL₁ : 0 < L₁) (hp₂ : p₂.Prime) (hp₂3 : 3 ≤ p₂) (hL₂ : 0 < L₂)
    (hl : 0 < l) (h₁ : L₁ ∣ l) (h₂ : L₂ ∣ l)
    (hee : e' * e = 1) (hμ₁ : pw e L₁ = 1 + (p₁ : Z3 d) * η₁)
    (hμ₂ : pw e L₂ = 1 + (p₂ : Z3 d) * η₂) (Z Z' : List ℕ)
    (hc : ∀ s < l, good β e e' η₁ p₁ L₁ Z Z' (s % L₁) = true ∨
      good β e e' η₂ p₂ L₂ Z Z' (s % L₂) = true) :
    ∀ k, (β * pw e k).b = 0 → k ∈ Z := by
  intro k hk
  rcases hc (k % l) (Nat.mod_lt _ hl) with h | h
  · rw [Nat.mod_mod_of_dvd _ h₁] at h
    exact good_sound β e e' η₁ p₁ L₁ hp₁ hp₁3 hL₁ hee hμ₁ Z Z' k hk h
  · rw [Nat.mod_mod_of_dvd _ h₂] at h
    exact good_sound β e e' η₂ p₂ L₂ hp₂ hp₂3 hL₂ hee hμ₂ Z Z' k hk h

def eps2 : Z3 2 := ⟨1, 1, 1⟩
def epsi2 : Z3 2 := ⟨-1, 1, 0⟩
theorem hee_i : epsi2 * eps2 = 1 := by decide
theorem hee_e : eps2 * epsi2 = 1 := by decide

theorem mu_e_5 : pw eps2 8 = 1 + ((5 : ℕ) : Z3 2) * (⟨3200, 2540, 2016⟩ : Z3 2) := by
  decide +kernel

theorem mu_e_7 : pw eps2 19 = 1 + ((7 : ℕ) : Z3 2) * (⟨6248749374, 4959635665, 3936465436⟩ : Z3 2) := by
  decide +kernel

theorem mu_e_11 : pw eps2 40 = 1 + ((11 : ℕ) : Z3 2) * (⟨7723745531355229200000, 6130340890803985326500, 4865654789492957686400⟩ : Z3 2) := by
  decide +kernel

theorem mu_e_29 : pw eps2 70 = 1 + ((29 : ℕ) : Z3 2) * (⟨1050942770130651925607065491993083125080, 834133829431885256029214643762586197122, 662052459161218661930379769710457357949⟩ : Z3 2) := by
  decide +kernel

theorem mu_e_31 : pw eps2 30 = 1 + ((31 : ℕ) : Z3 2) * (⟨3857211687964320, 3061470945569298, 2429891099783391⟩ : Z3 2) := by
  decide +kernel

theorem mu_i_5 : pw epsi2 8 = 1 + ((5 : ℕ) : Z3 2) * (⟨0, 20, -16⟩ : Z3 2) := by
  decide +kernel

theorem mu_i_7 : pw epsi2 19 = 1 + ((7 : ℕ) : Z3 2) * (⟨-7280, -20291, 20691⟩ : Z3 2) := by
  decide +kernel

theorem mu_i_11 : pw epsi2 40 = 1 + ((11 : ℕ) : Z3 2) * (⟨1047200000, 20603793500, -17012936400⟩ : Z3 2) := by
  decide +kernel

theorem mu_i_29 : pw epsi2 70 = 1 + ((29 : ℕ) : Z3 2) * (⟨-6251293847810685364, 4570296029997452696, 310621991055479007⟩ : Z3 2) := by
  decide +kernel

theorem mu_i_31 : pw epsi2 30 = 1 + ((31 : ℕ) : Z3 2) * (⟨5232924, 6013164, -8069187⟩ : Z3 2) := by
  decide +kernel

theorem cls0 : ∀ k, ((⟨-4, 2, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [1, 2] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls1 : ∀ k, ((⟨-4, 2, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [1, 2] (by decide +kernel)

theorem cls2 : ∀ k, ((⟨-3, 0, 2⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [0, 2] :=
  zeros_of_cover2 _ eps2 epsi2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_i mu_e_5 mu_e_11 _ [0] (by decide +kernel)

theorem cls3 : ∀ k, ((⟨-3, 0, 2⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover2 _ epsi2 eps2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_e mu_i_5 mu_i_11 _ [0, 2] (by decide +kernel)

theorem cls4 : ∀ k, ((⟨-2, -2, 3⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [2] :=
  zeros_of_cover2 _ eps2 epsi2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_i mu_e_5 mu_e_11 _ [1] (by decide +kernel)

theorem cls5 : ∀ k, ((⟨-2, -2, 3⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [1] :=
  zeros_of_cover2 _ epsi2 eps2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_e mu_i_5 mu_i_11 _ [2] (by decide +kernel)

theorem cls6 : ∀ k, ((⟨-2, 1, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls7 : ∀ k, ((⟨-2, 1, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls8 : ∀ k, ((⟨-2, 3, -1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_31 _ [] (by decide +kernel)

theorem cls9 : ∀ k, ((⟨-2, 3, -1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_31 _ [] (by decide +kernel)

theorem cls10 : ∀ k, ((⟨-1, 0, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [0] (by decide +kernel)

theorem cls11 : ∀ k, ((⟨-1, 0, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [0] (by decide +kernel)

theorem cls12 : ∀ k, ((⟨-1, 1, 0⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [1] :=
  zeros_of_cover1 _ eps2 epsi2 _ 7 19 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_7 _ [] (by decide +kernel)

theorem cls13 : ∀ k, ((⟨-1, 1, 0⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 7 19 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_7 _ [1] (by decide +kernel)

theorem cls14 : ∀ k, ((⟨-1, 2, 0⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls15 : ∀ k, ((⟨-1, 2, 0⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls16 : ∀ k, ((⟨0, -1, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_31 _ [] (by decide +kernel)

theorem cls17 : ∀ k, ((⟨0, -1, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_31 _ [] (by decide +kernel)

theorem cls18 : ∀ k, ((⟨0, -1, 2⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls19 : ∀ k, ((⟨0, -1, 2⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls20 : ∀ k, ((⟨0, 0, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [0, 1] (by decide +kernel)

theorem cls21 : ∀ k, ((⟨0, 0, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [0, 1] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [0] (by decide +kernel)

theorem cls22 : ∀ k, ((⟨0, 1, 0⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_31 _ [] (by decide +kernel)

theorem cls23 : ∀ k, ((⟨0, 1, 0⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_31 _ [] (by decide +kernel)

theorem cls24 : ∀ k, ((⟨0, 1, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_31 _ [] (by decide +kernel)

theorem cls25 : ∀ k, ((⟨0, 1, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_31 _ [] (by decide +kernel)

theorem cls26 : ∀ k, ((⟨0, 2, -1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [1] :=
  zeros_of_cover2 _ eps2 epsi2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_i mu_e_5 mu_e_11 _ [2] (by decide +kernel)

theorem cls27 : ∀ k, ((⟨0, 2, -1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [2] :=
  zeros_of_cover2 _ epsi2 eps2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_e mu_i_5 mu_i_11 _ [1] (by decide +kernel)

theorem cls28 : ∀ k, ((⟨0, 2, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls29 : ∀ k, ((⟨0, 2, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls30 : ∀ k, ((⟨1, -3, 2⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls31 : ∀ k, ((⟨1, -3, 2⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls32 : ∀ k, ((⟨1, -2, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [2] :=
  zeros_of_cover1 _ eps2 epsi2 _ 7 19 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_7 _ [] (by decide +kernel)

theorem cls33 : ∀ k, ((⟨1, -2, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 7 19 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_7 _ [2] (by decide +kernel)

theorem cls34 : ∀ k, ((⟨1, 0, 0⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover1 _ eps2 epsi2 _ 7 19 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_7 _ [0] (by decide +kernel)

theorem cls35 : ∀ k, ((⟨1, 0, 0⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover1 _ epsi2 eps2 _ 7 19 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_7 _ [0] (by decide +kernel)

theorem cls36 : ∀ k, ((⟨1, 0, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover2 _ eps2 epsi2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_i mu_e_5 mu_e_11 _ [0, 2] (by decide +kernel)

theorem cls37 : ∀ k, ((⟨1, 0, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [0, 2] :=
  zeros_of_cover2 _ epsi2 eps2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_e mu_i_5 mu_i_11 _ [0] (by decide +kernel)

theorem cls38 : ∀ k, ((⟨1, 1, -1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [1] :=
  zeros_of_cover2 _ eps2 epsi2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_i mu_e_5 mu_e_11 _ [1] (by decide +kernel)

theorem cls39 : ∀ k, ((⟨1, 1, -1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [1] :=
  zeros_of_cover2 _ epsi2 eps2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_e mu_i_5 mu_i_11 _ [1] (by decide +kernel)

theorem cls40 : ∀ k, ((⟨1, 1, 0⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [1] (by decide +kernel)

theorem cls41 : ∀ k, ((⟨1, 1, 0⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [1] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls42 : ∀ k, ((⟨1, 1, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 7 19 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_7 _ [1] (by decide +kernel)

theorem cls43 : ∀ k, ((⟨1, 1, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [1] :=
  zeros_of_cover1 _ epsi2 eps2 _ 7 19 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_7 _ [] (by decide +kernel)

theorem cls44 : ∀ k, ((⟨1, 3, -3⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [3] :=
  zeros_of_cover1 _ eps2 epsi2 _ 7 19 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_7 _ [] (by decide +kernel)

theorem cls45 : ∀ k, ((⟨1, 3, -3⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 7 19 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_7 _ [3] (by decide +kernel)

theorem cls46 : ∀ k, ((⟨2, -2, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls47 : ∀ k, ((⟨2, -2, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls48 : ∀ k, ((⟨2, -1, 0⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_31 _ [] (by decide +kernel)

theorem cls49 : ∀ k, ((⟨2, -1, 0⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_31 _ [] (by decide +kernel)

theorem cls50 : ∀ k, ((⟨2, 0, -1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [0, 1] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [0] (by decide +kernel)

theorem cls51 : ∀ k, ((⟨2, 0, -1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [0, 1] (by decide +kernel)

theorem cls52 : ∀ k, ((⟨2, 0, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover2 _ eps2 epsi2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_i mu_e_5 mu_e_11 _ [0, 3] (by decide +kernel)

theorem cls53 : ∀ k, ((⟨2, 0, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [0, 3] :=
  zeros_of_cover2 _ epsi2 eps2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_e mu_i_5 mu_i_11 _ [0] (by decide +kernel)

theorem cls54 : ∀ k, ((⟨2, 1, -2⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_31 _ [] (by decide +kernel)

theorem cls55 : ∀ k, ((⟨2, 1, -2⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_31 _ [] (by decide +kernel)

theorem cls56 : ∀ k, ((⟨2, 1, 0⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls57 : ∀ k, ((⟨2, 1, 0⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls58 : ∀ k, ((⟨2, 1, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_31 _ [] (by decide +kernel)

theorem cls59 : ∀ k, ((⟨2, 1, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_31 _ [] (by decide +kernel)

theorem cls60 : ∀ k, ((⟨2, 2, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [1, 2] (by decide +kernel)

theorem cls61 : ∀ k, ((⟨2, 2, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [1, 2] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls62 : ∀ k, ((⟨2, 2, 3⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover2 _ eps2 epsi2 _ _ 5 8 29 70 280 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_i mu_e_5 mu_e_29 _ [1] (by decide +kernel)

theorem cls63 : ∀ k, ((⟨2, 2, 3⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [1] :=
  zeros_of_cover2 _ epsi2 eps2 _ _ 5 8 29 70 280 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_e mu_i_5 mu_i_29 _ [] (by decide +kernel)

theorem cls64 : ∀ k, ((⟨2, 3, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls65 : ∀ k, ((⟨2, 3, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls66 : ∀ k, ((⟨3, -1, -1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [1] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls67 : ∀ k, ((⟨3, -1, -1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [1] (by decide +kernel)

theorem cls68 : ∀ k, ((⟨3, 1, 1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls69 : ∀ k, ((⟨3, 1, 1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls70 : ∀ k, ((⟨3, 2, 2⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [2] (by decide +kernel)

theorem cls71 : ∀ k, ((⟨3, 2, 2⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [2] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls72 : ∀ k, ((⟨3, 3, 2⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover2 _ eps2 epsi2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_i mu_e_5 mu_e_11 _ [1, 3] (by decide +kernel)

theorem cls73 : ∀ k, ((⟨3, 3, 2⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [1, 3] :=
  zeros_of_cover2 _ epsi2 eps2 _ _ 5 8 11 40 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_e mu_i_5 mu_i_11 _ [] (by decide +kernel)

theorem cls74 : ∀ k, ((⟨4, -3, 0⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls75 : ∀ k, ((⟨4, -3, 0⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls76 : ∀ k, ((⟨4, 0, -1⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover2 _ eps2 epsi2 _ _ 5 8 29 70 280 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_i mu_e_5 mu_e_29 _ [0] (by decide +kernel)

theorem cls77 : ∀ k, ((⟨4, 0, -1⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [0] :=
  zeros_of_cover2 _ epsi2 eps2 _ _ 5 8 29 70 280 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hee_e mu_i_5 mu_i_29 _ [0] (by decide +kernel)

theorem cls78 : ∀ k, ((⟨4, 1, -3⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_5 _ [] (by decide +kernel)

theorem cls79 : ∀ k, ((⟨4, 1, -3⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 5 8 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_5 _ [] (by decide +kernel)

theorem cls80 : ∀ k, ((⟨4, 3, 2⟩ : Z3 2) * pw eps2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ eps2 epsi2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_i
    mu_e_31 _ [] (by decide +kernel)

theorem cls81 : ∀ k, ((⟨4, 3, 2⟩ : Z3 2) * pw epsi2 k).b = 0 → k ∈ [] :=
  zeros_of_cover1 _ epsi2 eps2 _ 31 30 (by norm_num) (by norm_num) (by norm_num) hee_e
    mu_i_31 _ [] (by decide +kernel)


def boxL : List (Z3 2) := [⟨-4, 2, 1⟩, ⟨-3, 0, 2⟩, ⟨-2, -2, 3⟩, ⟨-2, 1, 1⟩, ⟨-2, 3, -1⟩, ⟨-1, 0, 1⟩, ⟨-1, 1, 0⟩, ⟨-1, 2, 0⟩, ⟨0, -1, 1⟩, ⟨0, -1, 2⟩, ⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 2, -1⟩, ⟨0, 2, 1⟩, ⟨1, -3, 2⟩, ⟨1, -2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, -1⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 3, -3⟩, ⟨2, -2, 1⟩, ⟨2, -1, 0⟩, ⟨2, 0, -1⟩, ⟨2, 0, 1⟩, ⟨2, 1, -2⟩, ⟨2, 1, 0⟩, ⟨2, 1, 1⟩, ⟨2, 2, 1⟩, ⟨2, 2, 3⟩, ⟨2, 3, 1⟩, ⟨3, -1, -1⟩, ⟨3, 1, 1⟩, ⟨3, 2, 2⟩, ⟨3, 3, 2⟩, ⟨4, -3, 0⟩, ⟨4, 0, -1⟩, ⟨4, 1, -3⟩, ⟨4, 3, 2⟩]

def candL : List (Z3 2) := [⟨2, 0, -1⟩, ⟨0, 0, 1⟩, ⟨-3, 0, 2⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨8, 0, -5⟩, ⟨-1, 0, 1⟩, ⟨1, 0, 0⟩, ⟨4, 0, -1⟩]

theorem zc_e : ∀ β ∈ boxL, ∀ k, (β * pw eps2 k).b = 0 → β * pw eps2 k ∈ candL := by
  intro β hβ k hk
  simp only [boxL, List.mem_cons, List.not_mem_nil, or_false] at hβ
  rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := cls0 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · have h := cls2 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · have h := cls4 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls6 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls8 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls10 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls12 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls14 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls16 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls18 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls20 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls22 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls24 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls26 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls28 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls30 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls32 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls34 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls36 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls38 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls40 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls42 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls44 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls46 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls48 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls50 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · have h := cls52 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls54 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls56 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls58 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls60 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls62 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls64 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls66 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls68 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls70 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls72 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls74 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls76 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls78 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls80 k hk
    simp only [List.not_mem_nil] at h

theorem zc_i : ∀ β ∈ boxL, ∀ k, (β * pw epsi2 k).b = 0 → β * pw epsi2 k ∈ candL := by
  intro β hβ k hk
  simp only [boxL, List.mem_cons, List.not_mem_nil, or_false] at hβ
  rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := cls1 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls3 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls5 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls7 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls9 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls11 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls13 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls15 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls17 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls19 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls21 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · have h := cls23 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls25 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls27 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls29 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls31 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls33 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls35 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls37 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · have h := cls39 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls41 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls43 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls45 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls47 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls49 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls51 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls53 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · have h := cls55 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls57 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls59 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls61 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · have h := cls63 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls65 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls67 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls69 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls71 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls73 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · have h := cls75 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls77 k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide
  · have h := cls79 k hk
    simp only [List.not_mem_nil] at h
  · have h := cls81 k hk
    simp only [List.not_mem_nil] at h

theorem cand_ok : ∀ x ∈ candL, ∀ v u D : ℤ, 1 ≤ u → 1 ≤ v → 1 ≤ D → D * u + 3 ≤ D * v →
    D ^ 2 * (v ^ 3 - 4 * u ^ 3) = v - 4 * u → (x = ⟨v, 0, -u⟩ ∨ x = ⟨-v, 0, u⟩) → False := by
  intro x hx v u D hu hv hD hX hk hxe
  simp only [candL, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hxe with h | h
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = 2 := by omega
      have eu : u = 1 := by omega
      subst ev eu
      nlinarith
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = -2 := by omega
      have eu : u = -1 := by omega
      subst ev eu
      nlinarith
  · rcases hxe with h | h
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = 0 := by omega
      have eu : u = -1 := by omega
      subst ev eu
      nlinarith
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = 0 := by omega
      have eu : u = 1 := by omega
      subst ev eu
      nlinarith
  · rcases hxe with h | h
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = -3 := by omega
      have eu : u = -2 := by omega
      subst ev eu
      nlinarith
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = 3 := by omega
      have eu : u = 2 := by omega
      subst ev eu
      nlinarith
  · rcases hxe with h | h
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = 1 := by omega
      have eu : u = -1 := by omega
      subst ev eu
      nlinarith
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = -1 := by omega
      have eu : u = 1 := by omega
      subst ev eu
      nlinarith
  · rcases hxe with h | h
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = 2 := by omega
      have eu : u = -1 := by omega
      subst ev eu
      nlinarith
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = -2 := by omega
      have eu : u = 1 := by omega
      subst ev eu
      nlinarith
  · rcases hxe with h | h
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = 8 := by omega
      have eu : u = 5 := by omega
      subst ev eu
      nlinarith
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = -8 := by omega
      have eu : u = -5 := by omega
      subst ev eu
      nlinarith
  · rcases hxe with h | h
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = -1 := by omega
      have eu : u = -1 := by omega
      subst ev eu
      nlinarith
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = 1 := by omega
      have eu : u = 1 := by omega
      subst ev eu
      nlinarith
  · rcases hxe with h | h
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = 1 := by omega
      have eu : u = 0 := by omega
      subst ev eu
      nlinarith
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = -1 := by omega
      have eu : u = 0 := by omega
      subst ev eu
      nlinarith
  · rcases hxe with h | h
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = 4 := by omega
      have eu : u = 1 := by omega
      subst ev eu
      nlinarith
    · simp only [Z3.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      have ev : v = -4 := by omega
      have eu : u = -1 := by omega
      subst ev eu
      nlinarith


/- ## Claim 3: reduction by units to a finite box (d = 2) -/

def adj2 (x : Z3 2) : Z3 2 := ⟨x.a ^ 2 - 2 * x.b * x.c, 2 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩

theorem mul_adj2 (x : Z3 2) : x * adj2 x = ((nm x : ℤ) : Z3 2) := by
  apply ext' <;> simp only [mul_a, mul_b, mul_c, adj2, intCast_a, intCast_b, intCast_c, nm] <;> ring

noncomputable def val (θ : ℝ) (x : Z3 2) : ℝ := x.a + x.b * θ + x.c * θ ^ 2

theorem val_mul (θ : ℝ) (hθ : θ ^ 3 = 2) (x y : Z3 2) : val θ (x * y) = val θ x * val θ y := by
  simp only [val, mul_a, mul_b, mul_c]; push_cast
  linear_combination (-(x.b : ℝ) * y.c - x.c * y.b - x.c * y.c * θ) * hθ

theorem val_intCast (θ : ℝ) (n : ℤ) : val θ (n : Z3 2) = n := by
  simp only [val, intCast_a, intCast_b, intCast_c]; push_cast; ring

theorem val_one (θ : ℝ) : val θ 1 = 1 := by
  simp only [val, one_a, one_b, one_c]; push_cast; ring

theorem val_adj_nonneg (θ : ℝ) (hθ : θ ^ 3 = 2) (x : Z3 2) : 0 ≤ val θ (adj2 x) := by
  have h : 2 * val θ (adj2 x) = ((x.a : ℝ) - x.b * θ) ^ 2 + ((x.b : ℝ) * θ - x.c * θ ^ 2) ^ 2 +
      ((x.c : ℝ) * θ ^ 2 - x.a) ^ 2 := by
    simp only [val, adj2]; push_cast
    linear_combination (-2 * (x.c : ℝ) * (-x.b + x.c * θ)) * hθ
  nlinarith [sq_nonneg ((x.a : ℝ) - x.b * θ), sq_nonneg ((x.b : ℝ) * θ - x.c * θ ^ 2),
    sq_nonneg ((x.c : ℝ) * θ ^ 2 - x.a)]

theorem val_key (θ : ℝ) (hθ : θ ^ 3 = 2) (x : Z3 2) :
    val θ x ^ 2 + 2 * val θ (adj2 x) = 3 * ((x.a : ℝ) ^ 2 + θ ^ 2 * x.b ^ 2 + θ ^ 4 * x.c ^ 2) := by
  simp only [val, adj2]; push_cast
  linear_combination (-2 * (x.c : ℝ) * (-x.b + x.c * θ)) * hθ

theorem val_nm (θ : ℝ) (hθ : θ ^ 3 = 2) (x : Z3 2) : val θ x * val θ (adj2 x) = nm x := by
  rw [← val_mul θ hθ, mul_adj2, val_intCast]

theorem val_pw (θ : ℝ) (hθ : θ ^ 3 = 2) (e : Z3 2) (n : ℕ) : val θ (pw e n) = val θ e ^ n := by
  induction n with
  | zero => exact val_one θ
  | succ n ih => rw [pw, val_mul θ hθ, ih, pow_succ]

theorem nm_one : nm (1 : Z3 d) = 1 := by simp [nm, one_a, one_b, one_c]

theorem nm_pw (e : Z3 d) (he : nm e = 1) (n : ℕ) : nm (pw e n) = 1 := by
  induction n with
  | zero => exact nm_one
  | succ n ih => rw [pw, nm_mul, ih, he, one_mul]

theorem box_bound (θ : ℝ) (hθ : θ ^ 3 = 2) (hθ0 : 0 < θ) (β : Z3 2) (h1 : 1 ≤ val θ β)
    (h2 : val θ β < 1 + θ + θ ^ 2) (hn : nm β ≤ 60) :
    400 * β.a ^ 2 + 625 * β.b ^ 2 + 976 * β.c ^ 2 < 18000 := by
  have hθ1 : θ < 1.26 := by nlinarith [sq_nonneg θ, sq_nonneg (θ - 1.26)]
  have hθ2 : 1.25 < θ := by nlinarith [sq_nonneg θ, sq_nonneg (θ - 1.25)]
  have hadj := val_adj_nonneg θ hθ β
  have hnm := val_nm θ hθ β
  have hnmR : (nm β : ℝ) ≤ 60 := by exact_mod_cast hn
  have hadj60 : val θ (adj2 β) ≤ 60 := by nlinarith
  have hkey := val_key θ hθ β
  have hE : (1 + θ + θ ^ 2) ^ 2 < 14.81 := by nlinarith
  have hsq : val θ β ^ 2 < 14.81 := by nlinarith
  have ht2 : (25 / 16 : ℝ) ≤ θ ^ 2 := by nlinarith
  have ht4 : θ ^ 4 = 2 * θ := by linear_combination θ * hθ
  have hR : 400 * (β.a : ℝ) ^ 2 + 625 * (β.b : ℝ) ^ 2 + 976 * (β.c : ℝ) ^ 2 < 18000 := by
    nlinarith [sq_nonneg (β.a : ℝ), sq_nonneg (β.b : ℝ), sq_nonneg (β.c : ℝ),
      mul_le_mul_of_nonneg_right ht2 (sq_nonneg (β.b : ℝ))]
  exact_mod_cast hR

theorem box_reduce (θ : ℝ) (hθ : θ ^ 3 = 2) (hθ0 : 0 < θ) (α : Z3 2) (hpos : 0 < nm α)
    (h60 : nm α ≤ 60) :
    ∃ β : Z3 2, ∃ m : ℕ, nm β = nm α ∧ 400 * β.a ^ 2 + 625 * β.b ^ 2 + 976 * β.c ^ 2 < 18000 ∧
      (α = β * pw eps2 m ∨ α = β * pw epsi2 m) := by
  have hEv : val θ eps2 = 1 + θ + θ ^ 2 := by simp [val, eps2]
  have hE1 : 1 < val θ eps2 := by rw [hEv]; nlinarith
  have hEpos : 0 < val θ eps2 := by linarith
  have hinv : val θ epsi2 * val θ eps2 = 1 := by rw [← val_mul θ hθ, hee_i, val_one]
  have hnme : nm eps2 = 1 := by decide
  have hnmi : nm epsi2 = 1 := by decide
  have hv : 0 < val θ α := by
    have h := val_nm θ hθ α
    have h' := val_adj_nonneg θ hθ α
    have hp : (0 : ℝ) < nm α := by exact_mod_cast hpos
    by_contra hc; push Not at hc; nlinarith
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hv hE1
  rcases n with m | m
  · -- n = m ≥ 0: β = α ε'^m
    simp only [Int.ofNat_eq_natCast, zpow_natCast] at hn1 hn2
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at hn2
    refine ⟨α * pw epsi2 m, m, by rw [nm_mul, nm_pw _ hnmi, mul_one], ?_, Or.inl ?_⟩
    · have hvb : val θ (α * pw epsi2 m) * val θ eps2 ^ m = val θ α := by
        rw [val_mul θ hθ, val_pw θ hθ, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
      have hpm : 0 < val θ eps2 ^ m := pow_pos hEpos m
      apply box_bound θ hθ hθ0
      · by_contra hc; push Not at hc
        have : val θ (α * pw epsi2 m) * val θ eps2 ^ m < 1 * val θ eps2 ^ m :=
          mul_lt_mul_of_pos_right hc hpm
        linarith
      · rw [← hEv]; by_contra hc; push Not at hc
        have : val θ eps2 * val θ eps2 ^ m ≤ val θ (α * pw epsi2 m) * val θ eps2 ^ m :=
          mul_le_mul_of_nonneg_right hc hpm.le
        rw [pow_succ] at hn2; nlinarith
      · rw [nm_mul, nm_pw _ hnmi, mul_one]; exact h60
    · rw [mul_assoc, pw_eq, pw_eq, ← mul_pow, hee_i, one_pow, mul_one]
  · -- n = -(m+1): β = α ε^(m+1)
    rw [zpow_negSucc] at hn1
    rw [show Int.negSucc m + 1 = -((m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast] at hn2
    refine ⟨α * pw eps2 (m + 1), m + 1, by rw [nm_mul, nm_pw _ hnme, mul_one], ?_, Or.inr ?_⟩
    · have hvb : val θ (α * pw eps2 (m + 1)) = val θ α * val θ eps2 ^ (m + 1) := by
        rw [val_mul θ hθ, val_pw θ hθ]
      have hpm : 0 < val θ eps2 ^ m := pow_pos hEpos m
      have hpm1 : 0 < val θ eps2 ^ (m + 1) := pow_pos hEpos (m + 1)
      apply box_bound θ hθ hθ0
      · rw [hvb]
        have := mul_le_mul_of_nonneg_right hn1 hpm1.le
        rwa [inv_mul_cancel₀ hpm1.ne'] at this
      · rw [hvb, ← hEv]
        calc val θ α * val θ eps2 ^ (m + 1) < (val θ eps2 ^ m)⁻¹ * val θ eps2 ^ (m + 1) :=
              mul_lt_mul_of_pos_right hn2 hpm1
          _ = val θ eps2 := by rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ hpm.ne', one_mul]
      · rw [nm_mul, nm_pw _ hnme, mul_one]; exact h60
    · rw [mul_assoc, pw_eq, pw_eq, ← mul_pow, hee_e, one_pow, mul_one]

def boxChk (x : Z3 2) : Bool :=
  !(decide (0 < nm x) && (60 % nm x == 0) &&
      decide (400 * x.a ^ 2 + 625 * x.b ^ 2 + 976 * x.c ^ 2 < 18000)) || boxL.contains x

theorem boxChk_all : ∀ i : ℕ, i < 13 → ∀ j : ℕ, j < 11 → ∀ k : ℕ, k < 9 →
    boxChk ⟨(i : ℤ) - 6, (j : ℤ) - 5, (k : ℤ) - 4⟩ = true := by
  decide +kernel

theorem box_mem (β : Z3 2) (h1 : 0 < nm β) (h2 : nm β ∣ 60)
    (h3 : 400 * β.a ^ 2 + 625 * β.b ^ 2 + 976 * β.c ^ 2 < 18000) : β ∈ boxL := by
  obtain ⟨a, b, c⟩ := β
  simp only at h3
  have ha : -6 ≤ a ∧ a ≤ 6 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg c]
  have hb : -5 ≤ b ∧ b ≤ 5 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg c]
  have hc : -4 ≤ c ∧ c ≤ 4 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  have H := boxChk_all (a + 6).toNat (by omega) (b + 5).toNat (by omega) (c + 4).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega)] at H
  simp only [add_sub_cancel_right] at H
  simp only [boxChk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_eq_false_iff_ne, List.contains_iff_mem] at H
  rcases H with ((H | H) | H) | H
  · exact absurd h1 H
  · exact absurd (Int.emod_eq_zero_of_dvd h2) H
  · exact absurd h3 H
  · exact H

/- ## Assembly -/

theorem k3_four_no_solution (n m : ℕ) (hm : n + 3 ≤ m)
    (h : (m + 1) * (m + 2) * (m + 3) = 4 * ((n + 1) * (n + 2) * (n + 3))) : False := by
  have hZ : ((m : ℤ) + 2) ^ 3 - ((m : ℤ) + 2) = 4 * (((n : ℤ) + 2) ^ 3 - ((n : ℤ) + 2)) := by
    have h' : ((m : ℤ) + 1) * ((m : ℤ) + 2) * ((m : ℤ) + 3) =
        4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)) := by exact_mod_cast h
    linear_combination h'
  obtain ⟨D, u, v, hD, hX, hY, hu, hv, -, hk, hdvd, hc0⟩ :=
    k3_reduce 4 ((m : ℤ) + 2) ((n : ℤ) + 2) (by norm_num) (by omega) (by omega) hZ
  have hX3 : D * u + 3 ≤ D * v := by rw [← hX, ← hY]; push_cast; omega
  obtain ⟨θ, hθ0, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ^ 3 = 2 :=
    ⟨(2 : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ), by positivity, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)⟩
  have key : ∀ α : Z3 2, 0 < nm α → nm α ∣ 60 → α.b = 0 → α ∈ candL := by
    intro α hpos hd hb
    obtain ⟨β, k, hnm, hbox, hα⟩ := box_reduce θ hθ hθ0 α hpos (Int.le_of_dvd (by norm_num) hd)
    have hβ : β ∈ boxL := box_mem β (by rw [hnm]; exact hpos) (by rw [hnm]; exact hd) hbox
    rcases hα with hα | hα
    · rw [hα] at hb ⊢; exact zc_e β hβ k hb
    · rw [hα] at hb ⊢; exact zc_i β hβ k hb
  rcases lt_or_gt_of_ne hc0 with hneg | hposc
  · have hα := key ⟨-v, 0, u⟩ (by simp only [nm]; nlinarith)
      (by simp only [nm]; rw [show (-v) ^ 3 + 2 * 0 ^ 3 + 2 ^ 2 * u ^ 3 - 3 * 2 * -v * 0 * u =
        -(v ^ 3 - 4 * u ^ 3) by ring]; exact (neg_dvd).mpr hdvd |>.trans (by norm_num)) rfl
    exact cand_ok _ hα v u D hu hv hD hX3 hk (Or.inr rfl)
  · have hα := key ⟨v, 0, -u⟩ (by simp only [nm]; nlinarith)
      (by simp only [nm]; rw [show v ^ 3 + 2 * 0 ^ 3 + 2 ^ 2 * (-u) ^ 3 - 3 * 2 * v * 0 * -u =
        v ^ 3 - 4 * u ^ 3 by ring]; exact hdvd.trans (by norm_num)) rfl
    exact cand_ok _ hα v u D hu hv hD hX3 hk (Or.inl rfl)

/-- Erdős 686, k = 3, N = 4: exactly the formal-conjectures statement `four_three`. -/
theorem erdos_686_four_three : type_of% @Erdos686.erdos_686.variants.four_three := by
  rintro ⟨n, m, hm, h⟩
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 3), Finset.prod_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.prod_singleton] at h
  rw [eq_div_iff (by positivity)] at h
  have h' : (m + 1) * (m + 2) * (m + 3) = 4 * ((n + 1) * (n + 2) * (n + 3)) := by
    exact_mod_cast h.symm
  exact k3_four_no_solution n m hm h'

end Bounty
