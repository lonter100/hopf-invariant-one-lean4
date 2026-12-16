import LeanEval.Topology.Hopf.AdamsAtiyah
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Complex K-theory interface and reduction for Adams' theorem (`→`)

This module defines `ComplexKTheoryForHopf`, a minimal functorial interface for
complex topological K-theory `K(-)` capturing exactly the axioms needed by the
Adams–Atiyah (1966) proof:

1. Contravariant `CommRing`-valued homotopy functor (`map`, `map_id`, `map_comp`,
   `map_homotopic`).
2. Bott/Künneth ring structure of even spheres `S^{2m}` (`m ≥ 1`) and `S^{2m} × S^{2m}`,
   used in `even_sphere_not_hSpace` to rule out `HSpace (S^{2m})` for all `m ≥ 1`.
3. Mapping-cone `AdamsConeAlgebra t` of the Hopf construction for an `HSpace` on
   `S^{2t - 1}` (`t ≥ 1`), used in `odd_sphere_hSpace_imp` to force `t ∈ {1, 2, 4}`
   (hence `n ∈ {1, 3, 7}`).
-/

namespace LeanEval.Topology.HopfInvariantOne

open ContinuousMap

/-- Functorial complex topological K-theory axioms sufficient for the Adams–Atiyah
proof of Adams' Hopf-invariant-one theorem on `HSpace Sⁿ`. -/
structure ComplexKTheoryForHopf where
  /-- Complex K-theory ring `K⁰(X)`. -/
  K : (X : Type) → [TopologicalSpace X] → Type
  [commRing : ∀ (X : Type) [TopologicalSpace X], CommRing (K X)]
  /-- Induced ring homomorphism `f* : K⁰(Y) →+* K⁰(X)`. -/
  map : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y], C(X, Y) → K Y →+* K X
  map_id : ∀ {X : Type} [TopologicalSpace X], map (ContinuousMap.id X) = RingHom.id (K X)
  map_comp : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)), map (g.comp f) = (map f).comp (map g)
  map_homotopic : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)},
    f.Homotopic g → map f = map g
  /-- Reduced Bott generator `u ∈ K̃⁰(S^{2m})` (`m ≥ 1`) satisfying `u² = 0`. -/
  evenGen : (m : ℕ) → 1 ≤ m →
    K (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1)
  evenGen_sq : ∀ (m : ℕ) (hm : 1 ≤ m), evenGen m hm * evenGen m hm = 0
  /-- Künneth characterization on `S^{2m} × S^{2m}` (`m ≥ 1`): any map
  `μ : S^{2m} × S^{2m} → S^{2m}` with left/right unit restrictions inducing the
  identity on `u` satisfies `μ*(u) = u₁ + u₂ + d • (u₁ * u₂)` for some `d : ℤ`,
  with `u₁ * u₂` 2-torsion-free. -/
  kunneth_unit_map : ∀ (m : ℕ) (hm : 1 ≤ m)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1)
    (μ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1)),
    map (μ.comp ((const _ e).prodMk (ContinuousMap.id _))) (evenGen m hm) = evenGen m hm →
    map (μ.comp ((ContinuousMap.id _).prodMk (const _ e))) (evenGen m hm) = evenGen m hm →
    let u₁ := map ContinuousMap.fst (evenGen m hm)
    let u₂ := map ContinuousMap.snd (evenGen m hm)
    u₁ * u₁ = 0 ∧ u₂ * u₂ = 0 ∧ (2 : ℤ) • (u₁ * u₂) ≠ 0 ∧
      ∃ d : ℤ, map μ (evenGen m hm) = u₁ + u₂ + d • (u₁ * u₂)
  /-- Hopf construction + Adams–Atiyah mapping-cone algebra `K(C_f)` for an
  `HSpace` on an odd sphere `S^{2t - 1}` (`t ≥ 1`). -/
  hopfCone : ∀ (t : ℕ), 1 ≤ t →
    HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * t))) 1) →
    AdamsConeAlgebra t

attribute [instance] ComplexKTheoryForHopf.commRing

/-- **Even-sphere exclusion**: for every `m ≥ 1`, `S^{2m}` is not an `HSpace`. -/
theorem even_sphere_not_hSpace (KT : ComplexKTheoryForHopf) {m : ℕ} (hm : 1 ≤ m) :
    ¬ Nonempty (HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1)) := by
  rintro ⟨h⟩
  let u := KT.evenGen m hm
  have hleft_hom :
      (h.hmul.comp ((const _ h.e).prodMk (ContinuousMap.id _))).Homotopic (ContinuousMap.id _) :=
    ⟨h.eHmul.toHomotopy⟩
  have hright_hom :
      (h.hmul.comp ((ContinuousMap.id _).prodMk (const _ h.e))).Homotopic (ContinuousMap.id _) :=
    ⟨h.hmulE.toHomotopy⟩
  have hleft_eq :
      KT.map (h.hmul.comp ((const _ h.e).prodMk (ContinuousMap.id _))) u = u := by
    rw [KT.map_homotopic hleft_hom, KT.map_id, RingHom.id_apply]
  have hright_eq :
      KT.map (h.hmul.comp ((ContinuousMap.id _).prodMk (const _ h.e))) u = u := by
    rw [KT.map_homotopic hright_hom, KT.map_id, RingHom.id_apply]
  obtain ⟨hu₁, hu₂, htors, d, hμ⟩ :=
    KT.kunneth_unit_map m hm h.e h.hmul hleft_eq hright_eq
  exact even_sphere_kunneth_contradiction (KT.map h.hmul) u
    (KT.map ContinuousMap.fst u) (KT.map ContinuousMap.snd u) d
    (KT.evenGen_sq m hm) hu₁ hu₂ hμ htors

/-- **Odd-sphere Adams–Atiyah theorem**: for `t ≥ 1`, if `S^{2t - 1}` is an `HSpace`,
then `t = 1`, `2`, or `4` (i.e. `2t - 1 ∈ {1, 3, 7}`). -/
theorem odd_sphere_hSpace_imp (KT : ComplexKTheoryForHopf) {t : ℕ} (ht : 1 ≤ t) :
    Nonempty (HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * t))) 1)) →
      t = 1 ∨ t = 2 ∨ t = 4 := by
  rintro ⟨h⟩
  exact adams_atiyah_algebraic ht (KT.hopfCone t ht h)

end LeanEval.Topology.HopfInvariantOne
