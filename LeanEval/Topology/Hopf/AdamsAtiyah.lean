import Mathlib.Tactic

/-!
# Algebraic and 2-adic number-theoretic core of Adams–Atiyah (1966)

This module contains a completely self-contained, zero-`sorry` Lean 4 proof of
the algebraic and arithmetic heart of J. F. Adams and M. F. Atiyah's 1966 K-theory
proof of the Hopf-invariant-one theorem:

1. **2-adic Lifting-the-Exponent (`two_pow_dvd_three_pow_sub_one_iff`)**:
   for `t ≥ 1`,
   `2 ^ t ∣ 3 ^ t - 1 ↔ t = 1 ∨ t = 2 ∨ t = 4`.
2. **Adams' `ψ₂ / ψ₃` mapping-cone relation (`adams_atiyah_algebraic`)**:
   any commutative ring data `AdamsConeAlgebra t` modelling `K(C_f)` with Adams
   operations `ψ₂, ψ₃` satisfying `ψ₂ ∘ ψ₃ = ψ₃ ∘ ψ₂` and `ψ₂(x) ≡ x² (mod 2)`
   forces `2 ^ t ∣ 3 ^ t - 1`, hence `t ∈ {1, 2, 4}` (corresponding to spheres
   `S^{2t-1}` for `n ∈ {1, 3, 7}`).
3. **Even-sphere exclusion (`even_sphere_kunneth_contradiction`)**:
   for an H-space on `S^{2m}` (`m ≥ 1`), squaring `μ*(u) = u₁ + u₂ + d • (u₁ * u₂)`
   yields `2 • (u₁ * u₂) = 0`, contradicting Künneth torsion-freeness.
-/

namespace LeanEval.Topology.HopfInvariantOne

/-! ## Elementary 2-adic arithmetic for `3 ^ t - 1` -/

/-- For odd `m`, `3 ^ m ≡ 3 (mod 4)`. -/
theorem three_pow_odd_mod_four {m : ℕ} (hm : m % 2 = 1) : 3 ^ m % 4 = 3 := by
  have hm' : m = 2 * (m / 2) + 1 := by omega
  rw [hm', pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- Base case `k = 1` of the 2-adic valuation of `3 ^ (2^k * m) - 1`:
for odd `m`, `3 ^ (2 * m) % 16 = 9`, so `3 ^ (2 * m) = 1 + 8 * u` with `u` odd. -/
private lemma three_pow_two_mul_odd {m : ℕ} (hm : m % 2 = 1) :
    ∃ u : ℕ, u % 2 = 1 ∧ 3 ^ (2 * m) = 1 + 2 ^ 3 * u := by
  have hm' : m = 2 * (m / 2) + 1 := by omega
  have hmod16 : 3 ^ (2 * m) % 16 = 9 := by
    rw [hm', show 2 * (2 * (m / 2) + 1) = 4 * (m / 2) + 2 by omega, pow_add, pow_mul,
      Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hge : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
  refine ⟨(3 ^ (2 * m) - 1) / 8, ?_, ?_⟩ <;> omega

/-- 2-adic valuation of `3 ^ (2^k * m) - 1` for `k ≥ 1` and odd `m`:
`v₂(3 ^ (2^k * m) - 1) = k + 2`, i.e. `3 ^ (2^k * m) = 1 + 2^(k + 2) * u` with `u` odd. -/
theorem three_pow_two_pow_mul_odd :
    ∀ {k m : ℕ}, 1 ≤ k → m % 2 = 1 → ∃ u : ℕ, u % 2 = 1 ∧ 3 ^ (2 ^ k * m) = 1 + 2 ^ (k + 2) * u
  | 0, _, hk, _ => by omega
  | 1, m, _, hm => by
    simpa [pow_one] using three_pow_two_mul_odd hm
  | k + 2, m, _, hm => by
    obtain ⟨u, hu, heq⟩ := three_pow_two_pow_mul_odd (k := k + 1) (m := m) (by omega) hm
    have hpow : 3 ^ (2 ^ (k + 2) * m) = (3 ^ (2 ^ (k + 1) * m)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    have heven : 2 ∣ 2 ^ (k + 2) := dvd_pow_self 2 (by omega)
    refine ⟨u + 2 ^ (k + 2) * u ^ 2, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := heven
      rw [hq, Nat.mul_assoc]
      omega
    · rw [hpow, heq]
      have hp2 : 2 ^ (k + 2 + 2) = 2 * 2 ^ (k + 1 + 2) := by
        rw [show k + 2 + 2 = (k + 1 + 2) + 1 by omega, pow_succ']
      have hsq : 2 ^ (k + 1 + 2) * 2 ^ (k + 1 + 2) = 2 ^ (k + 2 + 2) * 2 ^ (k + 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc
        (1 + 2 ^ (k + 1 + 2) * u) ^ 2
            = 1 + 2 * 2 ^ (k + 1 + 2) * u + (2 ^ (k + 1 + 2) * 2 ^ (k + 1 + 2)) * u ^ 2 := by ring
        _ = 1 + 2 ^ (k + 2 + 2) * (u + 2 ^ (k + 2) * u ^ 2) := by
            rw [hp2, hsq]
            ring

/-- Hence `2 ^ (k + 3)` never divides `3 ^ (2^k * m) - 1` when `k ≥ 1` and `m` is odd. -/
theorem not_two_pow_add_three_dvd {k m : ℕ} (hk : 1 ≤ k) (hm : m % 2 = 1) :
    ¬ (2 ^ (k + 3) ∣ 3 ^ (2 ^ k * m) - 1) := by
  intro hdvd
  obtain ⟨u, hu, heq⟩ := three_pow_two_pow_mul_odd hk hm
  have hsub : 3 ^ (2 ^ k * m) - 1 = 2 ^ (k + 2) * u := by omega
  rw [hsub, show k + 3 = (k + 2) + 1 by omega, pow_succ] at hdvd
  have h2u : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos (k + 2)) hdvd
  omega

private lemma exists_two_pow_mul_odd :
    ∀ t : ℕ, 1 ≤ t → ∃ k m : ℕ, m % 2 = 1 ∧ t = 2 ^ k * m := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    by_cases hodd : t % 2 = 1
    · exact ⟨0, t, hodd, by simp⟩
    · have hlt : t / 2 < t := Nat.div_lt_self ht (by omega)
      have hge : 1 ≤ t / 2 := by omega
      obtain ⟨k, m, hm, hdiv⟩ := ih (t / 2) hlt hge
      refine ⟨k + 1, m, hm, ?_⟩
      rw [pow_succ', mul_assoc, ← hdiv]
      omega

private lemma add_two_lt_two_pow : ∀ k : ℕ, 3 ≤ k → k + 2 < 2 ^ k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, _ => by norm_num
  | k + 4, _ => by
    have ih := add_two_lt_two_pow (k + 3) (by omega)
    rw [pow_succ]
    omega

/-- **Adams–Atiyah arithmetic theorem**: for `t ≥ 1`, `2^t` divides `3^t - 1`
if and only if `t = 1`, `t = 2`, or `t = 4` (corresponding to `S¹, S³, S⁷`). -/
theorem two_pow_dvd_three_pow_sub_one_iff {t : ℕ} (ht : 1 ≤ t) :
    2 ^ t ∣ 3 ^ t - 1 ↔ t = 1 ∨ t = 2 ∨ t = 4 := by
  constructor
  · intro hdvd
    by_cases hodd : t % 2 = 1
    · have hmod := three_pow_odd_mod_four hodd
      by_contra hne1
      have ht2 : 2 ≤ t := by omega
      have h4t : 4 ∣ 2 ^ t := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.pow_dvd_pow 2 ht2
      have h4 : 4 ∣ 3 ^ t - 1 := dvd_trans h4t hdvd
      have hge : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by omega)
      omega
    · obtain ⟨k, m, hm, rfl⟩ := exists_two_pow_mul_odd t ht
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · simp at hodd; omega
        · omega
      have hnot := not_two_pow_add_three_dvd hk1 hm
      have hle : 2 ^ k * m ≤ k + 2 := by
        by_contra hgt
        have hlt : k + 3 ≤ 2 ^ k * m := by omega
        have hd : 2 ^ (k + 3) ∣ 2 ^ (2 ^ k * m) := Nat.pow_dvd_pow 2 hlt
        exact hnot (dvd_trans hd hdvd)
      have hk3 : k < 3 := by
        by_contra hkge
        have hbig := add_two_lt_two_pow k (by omega)
        have hm1 : 1 ≤ m := by omega
        have : 2 ^ k ≤ 2 ^ k * m := Nat.le_mul_of_pos_right _ hm1
        omega
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · have : m = 1 := by simp at hle; omega
        subst this; right; left; norm_num
      · have : m = 1 := by simp at hle; omega
        subst this; right; right; norm_num
  · rintro (rfl | rfl | rfl) <;> decide

/-! ## Algebraic Adams–Atiyah relation in `K(C_f)` -/

/-- Algebraic abstraction of the complex K-theory ring `K(C_f)` of the mapping
cone `C_f` of a map `f : S^{4t-1} → S^{2t}` (`m = 2t`), together with the
Adams operations `ψ₂, ψ₃ : R →+* R` and the `y`-coordinate functional. -/
structure AdamsConeAlgebra (t : ℕ) where
  R : Type*
  [commRing : CommRing R]
  x : R
  y : R
  hopf : ℤ
  hopf_unit : hopf = 1 ∨ hopf = -1
  x_mul_x : x * x = hopf • y
  ψ₂ : R →+* R
  ψ₃ : R →+* R
  a₂ : ℤ
  a₃ : ℤ
  ψ₂_x : ψ₂ x = ((2 : ℤ) ^ t) • x + a₂ • y
  ψ₂_y : ψ₂ y = ((2 : ℤ) ^ (2 * t)) • y
  ψ₃_x : ψ₃ x = ((3 : ℤ) ^ t) • x + a₃ • y
  ψ₃_y : ψ₃ y = ((3 : ℤ) ^ (2 * t)) • y
  ψ_comm : ψ₂ (ψ₃ x) = ψ₃ (ψ₂ x)
  /-- `ψ₂(x) ≡ x² (mod 2)` in `K(C_f)`. -/
  ψ₂_mod_two : ∃ w : R, ψ₂ x = x * x + (2 : ℤ) • w
  /-- Linear projection onto the `y`-generator of `K̃(C_f)`. -/
  yCoord : R →+ ℤ
  yCoord_x : yCoord x = 0
  yCoord_y : yCoord y = 1

attribute [instance] AdamsConeAlgebra.commRing

/-- **Adams–Atiyah ring calculation**: in any `AdamsConeAlgebra t` (`t ≥ 1`),
commutativity `ψ₂ ∘ ψ₃ = ψ₃ ∘ ψ₂` together with `ψ₂ x ≡ x² (mod 2)` implies
`2^t ∣ 3^t - 1`, hence `t = 1`, `2`, or `4`. -/
theorem adams_atiyah_algebraic {t : ℕ} (ht : 1 ≤ t) (A : AdamsConeAlgebra t) :
    t = 1 ∨ t = 2 ∨ t = 4 := by
  -- 1. `a₂` is odd because `a₂ ≡ hopf ≡ 1 (mod 2)`
  obtain ⟨w, hw⟩ := A.ψ₂_mod_two
  have hcoord_mod := congrArg A.yCoord hw
  rw [A.ψ₂_x, A.x_mul_x, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    A.yCoord_x, A.yCoord_y] at hcoord_mod
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcoord_mod
  have ha₂_odd : A.a₂ % 2 = 1 := by
    rcases A.hopf_unit with h1 | h1 <;> rw [h1] at hcoord_mod <;> omega
  -- 2. Equate the `y`-coordinates of `ψ₂ (ψ₃ x)` and `ψ₃ (ψ₂ x)`
  have hlhs : A.ψ₂ (A.ψ₃ A.x) =
      ((2 : ℤ) ^ t * (3 : ℤ) ^ t) • A.x +
        ((3 : ℤ) ^ t * A.a₂ + (2 : ℤ) ^ (2 * t) * A.a₃) • A.y := by
    rw [A.ψ₃_x, map_add, map_zsmul, map_zsmul, A.ψ₂_x, A.ψ₂_y]
    simp only [smul_add, smul_smul]
    rw [add_assoc]
    congr 1
    · congr 1; ring
    · rw [← add_smul]
      congr 1; ring
  have hrhs : A.ψ₃ (A.ψ₂ A.x) =
      ((2 : ℤ) ^ t * (3 : ℤ) ^ t) • A.x +
        ((2 : ℤ) ^ t * A.a₃ + (3 : ℤ) ^ (2 * t) * A.a₂) • A.y := by
    rw [A.ψ₂_x, map_add, map_zsmul, map_zsmul, A.ψ₃_x, A.ψ₃_y]
    simp only [smul_add, smul_smul]
    rw [add_assoc]
    congr 1
    rw [← add_smul]
    congr 1; ring
  have heq := A.ψ_comm
  rw [hlhs, hrhs] at heq
  have hcoeff := congrArg A.yCoord heq
  simp only [map_add, map_zsmul, A.yCoord_x, A.yCoord_y, smul_eq_mul, mul_zero, zero_add,
    mul_one] at hcoeff
  -- 3. `2^t ∣ 3^t * (3^t - 1) * a₂` in `ℤ`, hence `2^t ∣ 3^t - 1` in `ℕ`
  have hdivZ : ((2 : ℤ) ^ t) ∣ (3 : ℤ) ^ t * ((3 : ℤ) ^ t - 1) * A.a₂ := by
    refine ⟨((2 : ℤ) ^ t - 1) * A.a₃, ?_⟩
    have h2 : (2 : ℤ) ^ (2 * t) = (2 : ℤ) ^ t * (2 : ℤ) ^ t := by
      rw [two_mul, pow_add]
    have h3 : (3 : ℤ) ^ (2 * t) = (3 : ℤ) ^ t * (3 : ℤ) ^ t := by
      rw [two_mul, pow_add]
    rw [h2, h3] at hcoeff
    linarith
  have h3ge : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by omega)
  have hcast : ((3 : ℤ) ^ t - 1) = ((3 ^ t - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub h3ge]
    push_cast
    rfl
  rw [hcast] at hdivZ
  have hnat : 2 ^ t ∣ (3 ^ t * (3 ^ t - 1)) * A.a₂.natAbs := by
    have hdiv' : ((2 ^ t : ℕ) : ℤ) ∣ ((3 ^ t * (3 ^ t - 1) : ℕ) : ℤ) * A.a₂ := by
      simpa [Nat.cast_mul] using hdivZ
    have h1 := Int.natAbs_dvd_natAbs.mpr hdiv'
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hcop_a₂ : Nat.Coprime (2 ^ t) A.a₂.natAbs := by
    refine Nat.Coprime.pow_left t ?_
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
    intro hd2
    have hd2z : (2 : ℤ) ∣ A.a₂ := Int.natCast_dvd.mpr hd2
    obtain ⟨q, hq⟩ := hd2z
    omega
  have hnat1 : 2 ^ t ∣ 3 ^ t * (3 ^ t - 1) := hcop_a₂.dvd_of_dvd_mul_right hnat
  have hcop_3 : Nat.Coprime (2 ^ t) (3 ^ t) :=
    Nat.Coprime.pow t t (by norm_num)
  have hnat2 : 2 ^ t ∣ 3 ^ t - 1 := hcop_3.dvd_of_dvd_mul_left hnat1
  exact (two_pow_dvd_three_pow_sub_one_iff ht).mp hnat2

/-! ## Even-sphere (`n = 2m ≥ 2`) contradiction from `K(S^{2m} × S^{2m})` -/

/-- For an even sphere `S^{2m}` (`m ≥ 1`), `K̃(S^{2m}) = ℤ·u` satisfies `u² = 0`.
An H-space multiplication `μ` induces `μ*(u) = u₁ + u₂ + d • (u₁ * u₂)` in
`K(S^{2m} × S^{2m})`, whose square gives `2 • (u₁ * u₂) = 0`, contradicting
that `u₁ * u₂` is non-torsion (generator of `K̃(S^{4m})`). -/
theorem even_sphere_kunneth_contradiction {R S : Type*} [CommRing R] [CommRing S]
    (μstar : R →+* S) (u : R) (u₁ u₂ : S) (d : ℤ)
    (hu : u * u = 0)
    (hu₁ : u₁ * u₁ = 0)
    (hu₂ : u₂ * u₂ = 0)
    (hμ : μstar u = u₁ + u₂ + d • (u₁ * u₂))
    (htors : (2 : ℤ) • (u₁ * u₂) ≠ 0) : False := by
  have hsq : μstar (u * u) = 0 := by rw [hu, map_zero]
  rw [map_mul, hμ] at hsq
  have hexpand :
      (u₁ + u₂ + d • (u₁ * u₂)) * (u₁ + u₂ + d • (u₁ * u₂)) = (2 : ℤ) • (u₁ * u₂) := by
    calc
      (u₁ + u₂ + d • (u₁ * u₂)) * (u₁ + u₂ + d • (u₁ * u₂))
          = (u₁ * u₁) + (u₂ * u₂) + (2 : ℤ) • (u₁ * u₂)
            + (2 * d) • ((u₁ * u₁) * u₂) + (2 * d) • (u₁ * (u₂ * u₂))
            + (d * d) • ((u₁ * u₁) * (u₂ * u₂)) := by
              simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
              ring
      _ = (2 : ℤ) • (u₁ * u₂) := by
            rw [hu₁, hu₂]
            simp only [zero_mul, mul_zero, smul_zero, add_zero, zero_add]
  rw [hexpand] at hsq
  exact htors hsq

end LeanEval.Topology.HopfInvariantOne
