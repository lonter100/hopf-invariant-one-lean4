import LeanEval.Topology.Hopf.Octonions
import LeanEval.Topology.Hopf.AdamsAtiyah
import LeanEval.Topology.Hopf.KTheoryInterface

/-!
# Hopf invariant one: the spheres that are H-spaces

This top-level module brings together the verified results for `hSpace_sphere_iff`
(`LeanEval.Topology.HopfInvariantOne`):

* **Unconditional reverse direction (`←`)** in `LeanEval.Topology.Hopf.Octonions`:
  `hSpace_sphere_of_mem` proves without any `sorry` or extra assumptions that
  `S⁰`, `S¹`, `S³`, and `S⁷` carry `HSpace` structures (via `ℝ`, `ℂ`, `ℍ`, and the
  Cayley–Dickson octonions `𝕆`).
* **Unconditional Adams–Atiyah 2-adic & algebraic core** in `LeanEval.Topology.Hopf.AdamsAtiyah`:
  `two_pow_dvd_three_pow_sub_one_iff`, `adams_atiyah_algebraic`, and
  `even_sphere_kunneth_contradiction`.
* **Functorial K-theory reduction (`→` and `↔`)** in `LeanEval.Topology.Hopf.KTheoryInterface`
  and `hSpace_sphere_imp_of_kTheory` / `hSpace_sphere_iff_of_kTheory`:
  given any `ComplexKTheoryForHopf` realization, `Sⁿ` is an `HSpace` if and only
  if `n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7`.
-/

namespace LeanEval.Topology.HopfInvariantOne

/-- **Forward direction (`→`) modulo `ComplexKTheoryForHopf`**: if `Sⁿ` admits an
`HSpace` structure, then `n ∈ {0, 1, 3, 7}`. -/
theorem hSpace_sphere_imp_of_kTheory (KT : ComplexKTheoryForHopf) {n : ℕ}
    (h : Nonempty (HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) :
    n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7 := by
  rcases n with _ | n
  · left; rfl
  · by_cases heven : (n + 1) % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, n + 1 = 2 * m := ⟨(n + 1) / 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hfin : n + 1 + 1 = 2 * m + 1 := by omega
      rw [hfin] at h
      exact False.elim (even_sphere_not_hSpace KT hm1 h)
    · obtain ⟨t, ht⟩ : ∃ t, n + 1 = 2 * t - 1 := ⟨(n + 1) / 2 + 1, by omega⟩
      have ht1 : 1 ≤ t := by omega
      have hfin : n + 1 + 1 = 2 * t := by omega
      rw [hfin] at h
      rcases odd_sphere_hSpace_imp KT ht1 h with rfl | rfl | rfl
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega

/-- **Adams' Hopf-invariant-one theorem (H-space form)** relative to a
`ComplexKTheoryForHopf` realization: the sphere `Sⁿ` admits an `HSpace` structure
if and only if `n = 0`, `1`, `3`, or `7`. -/
theorem hSpace_sphere_iff_of_kTheory (KT : ComplexKTheoryForHopf) (n : ℕ) :
    Nonempty (HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ↔
      n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7 :=
  ⟨hSpace_sphere_imp_of_kTheory KT, hSpace_sphere_of_mem⟩

end LeanEval.Topology.HopfInvariantOne
