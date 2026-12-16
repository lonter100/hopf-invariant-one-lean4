import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.HSpaces

/-!
# Normed division algebras (`ℝ`, `ℂ`, `ℍ`, `𝕆`) and `HSpace` structures on `S⁰, S¹, S³, S⁷`

This module formalizes the complete reverse direction (`←`) of Adams' theorem:
the unit spheres `S⁰`, `S¹`, `S³`, and `S⁷` carry `HSpace` structures induced by
real, complex, quaternion, and octonion multiplication.

Because Mathlib has no built-in octonion algebra, we explicitly construct:
* `quatMul` on `EuclideanSpace ℝ (Fin 4)` (Hamilton's quaternions `ℍ`) with Euler's
  four-square identity,
* `octMul` on `EuclideanSpace ℝ (Fin 8)` (Cayley–Dickson octonions `𝕆`) with
  Degen's eight-square identity, plus proofs of non-commutativity (`octMul_not_comm`)
  and non-associativity (`octMul_not_assoc`),
* `NormedUnitalMul.toHSpaceUnitSphere`, showing that any continuous unital
  norm-multiplicative binary operation on `EuclideanSpace ℝ (Fin k)` makes its
  unit sphere an `HSpace` (via `IsTopologicalGroup.toHSpace`).
-/

namespace LeanEval.Topology.HopfInvariantOne

open ContinuousMap

noncomputable section

private def transportHomotopyRel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {f₀ f₁ : C(X, X)} {x₀ : X}
    (H : f₀.HomotopyRel f₁ {x₀})
    {g₀ g₁ : C(Y, Y)}
    (hg₀ : ∀ y, g₀ y = e (f₀ (e.symm y)))
    (hg₁ : ∀ y, g₁ y = e (f₁ (e.symm y))) :
    g₀.HomotopyRel g₁ {e x₀} where
  toFun p := e (H (p.1, e.symm p.2))
  continuous_toFun := by fun_prop
  map_zero_left y := by
    have hz : H.toFun (0, e.symm y) = f₀ (e.symm y) := H.map_zero_left (e.symm y)
    change e (H.toFun (0, e.symm y)) = g₀ y
    rw [hz, hg₀]
  map_one_left y := by
    have ho : H.toFun (1, e.symm y) = f₁ (e.symm y) := H.map_one_left (e.symm y)
    change e (H.toFun (1, e.symm y)) = g₁ y
    rw [ho, hg₁]
  prop' t y hy := by
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hp : H.toFun (t, x₀) = f₀ x₀ := H.prop' t x₀ (Set.mem_singleton x₀)
    change e (H.toFun (t, e.symm (e x₀))) = g₀ (e x₀)
    rw [e.symm_apply_apply, hp, hg₀, e.symm_apply_apply]

/-- Transport an `HSpace` structure across a homeomorphism `e : X ≃ₜ Y`. -/
@[instance_reducible]
def hSpaceOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : HSpace X) : HSpace Y where
  hmul :=
    ⟨fun p => e (h.hmul (e.symm p.1, e.symm p.2)),
      e.continuous.comp <| h.hmul.continuous.comp <|
        (e.symm.continuous.comp continuous_fst).prodMk
          (e.symm.continuous.comp continuous_snd)⟩
  e := e h.e
  hmul_e_e := by
    simp only [coe_mk, Homeomorph.symm_apply_apply, h.hmul_e_e]
  eHmul :=
    transportHomotopyRel e h.eHmul
      (fun y => by simp [Homeomorph.symm_apply_apply])
      (fun y => by simp)
  hmulE :=
    transportHomotopyRel e h.hmulE
      (fun y => by simp [Homeomorph.symm_apply_apply])
      (fun y => by simp)

/-- A continuous, strictly unital, norm-multiplicative multiplication on
`EuclideanSpace ℝ (Fin k)`. Neither associativity nor commutativity is required,
so octonions (`k = 8`) satisfy all hypotheses. -/
structure NormedUnitalMul (k : ℕ) where
  one : EuclideanSpace ℝ (Fin k)
  mul : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)
  continuous_mul :
    Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) => mul p.1 p.2)
  norm_one : ‖one‖ = 1
  norm_sq_mul : ∀ x y, ‖mul x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x

/-- Any `NormedUnitalMul k` restricts to a continuous unital multiplication on
the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1`, yielding an
`HSpace` via `IsTopologicalGroup.toHSpace`. -/
@[instance_reducible]
def NormedUnitalMul.toHSpaceUnitSphere {k : ℕ} (M : NormedUnitalMul k) :
    HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1
  let oneS : S := ⟨M.one, by rw [mem_sphere_zero_iff_norm]; exact M.norm_one⟩
  let mulS : S → S → S := fun x y => ⟨M.mul x.1 y.1, by
    rw [mem_sphere_zero_iff_norm]
    have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    have hsq : ‖M.mul x.1 y.1‖ ^ 2 = 1 := by
      rw [M.norm_sq_mul, hx, hy]; ring
    nlinarith [norm_nonneg (M.mul x.1 y.1)]⟩
  letI : MulOneClass S :=
    { one := oneS
      mul := mulS
      one_mul := fun x => Subtype.ext (M.one_mul x.1)
      mul_one := fun x => Subtype.ext (M.mul_one x.1) }
  letI : ContinuousMul S :=
    ⟨continuous_induced_rng.mpr <|
      M.continuous_mul.comp <|
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)⟩
  exact IsTopologicalGroup.toHSpace S

private lemma continuous_toLp_fn {k : ℕ}
    (f : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → Fin k → ℝ)
    (hf : ∀ i, Continuous (fun p => f p i)) :
    Continuous (fun p => WithLp.toLp 2 (f p)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp (continuous_pi hf)

private lemma continuous_fst_coord {k : ℕ} (i : Fin k) :
    Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) => p.1.ofLp i) :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).comp continuous_fst)

private lemma continuous_snd_coord {k : ℕ} (i : Fin k) :
    Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) => p.2.ofLp i) :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).comp continuous_snd)

/-! ## Dimension 1 (`ℝ` on `Fin 1`, unit sphere `S⁰`) -/

private def realVec (a0 : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![a0]

/-- Real multiplication on `EuclideanSpace ℝ (Fin 1)`. -/
def realMul : NormedUnitalMul 1 where
  one := realVec 1
  mul x y := realVec (x.ofLp 0 * y.ofLp 0)
  continuous_mul := by
    refine continuous_toLp_fn _ fun i => ?_
    fin_cases i
    exact (continuous_fst_coord 0).mul (continuous_snd_coord 0)
  norm_one := by
    have hsq : ‖realVec 1‖ ^ 2 = 1 := by
      simp [realVec, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (realVec 1)]
  norm_sq_mul x y := by
    simp [realVec, EuclideanSpace.norm_sq_eq]
    rw [mul_pow, sq_abs, sq_abs]
  one_mul x := by ext i; fin_cases i; simp [realVec]
  mul_one x := by ext i; fin_cases i; simp [realVec]

/-- `S⁰` is an `HSpace` via real multiplication. -/
theorem hSpace_sphere_zero :
    Nonempty (HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
  ⟨realMul.toHSpaceUnitSphere⟩

/-! ## Dimension 2 (`ℂ` on `Fin 2`, unit sphere `S¹`) -/

private def complexVec (a0 a1 : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a0, a1]

/-- Complex multiplication on `EuclideanSpace ℝ (Fin 2)`. -/
def complexMul : NormedUnitalMul 2 where
  one := complexVec 1 0
  mul x y := complexVec
    (x.ofLp 0 * y.ofLp 0 - x.ofLp 1 * y.ofLp 1)
    (x.ofLp 0 * y.ofLp 1 + x.ofLp 1 * y.ofLp 0)
  continuous_mul := by
    refine continuous_toLp_fn _ fun i => ?_
    fin_cases i
    · exact ((continuous_fst_coord 0).mul (continuous_snd_coord 0)).sub
        ((continuous_fst_coord 1).mul (continuous_snd_coord 1))
    · exact ((continuous_fst_coord 0).mul (continuous_snd_coord 1)).add
        ((continuous_fst_coord 1).mul (continuous_snd_coord 0))
  norm_one := by
    have hsq : ‖complexVec 1 0‖ ^ 2 = 1 := by
      simp [complexVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (complexVec 1 0)]
  norm_sq_mul x y := by
    simp [complexVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  one_mul x := by ext i; fin_cases i <;> simp [complexVec]
  mul_one x := by ext i; fin_cases i <;> simp [complexVec]

/-- `S¹` is an `HSpace` via complex multiplication. -/
theorem hSpace_sphere_one :
    Nonempty (HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  ⟨complexMul.toHSpaceUnitSphere⟩

/-! ## Dimension 4 (`ℍ` Quaternions on `Fin 4`, unit sphere `S³`) -/

private def quatVec (a0 a1 a2 a3 : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![a0, a1, a2, a3]

/-- Hamilton quaternion multiplication on `EuclideanSpace ℝ (Fin 4)`. -/
def quatMul : NormedUnitalMul 4 where
  one := quatVec 1 0 0 0
  mul x y := quatVec
    (x.ofLp 0 * y.ofLp 0 - x.ofLp 1 * y.ofLp 1 - x.ofLp 2 * y.ofLp 2 - x.ofLp 3 * y.ofLp 3)
    (x.ofLp 0 * y.ofLp 1 + x.ofLp 1 * y.ofLp 0 + x.ofLp 2 * y.ofLp 3 - x.ofLp 3 * y.ofLp 2)
    (x.ofLp 0 * y.ofLp 2 - x.ofLp 1 * y.ofLp 3 + x.ofLp 2 * y.ofLp 0 + x.ofLp 3 * y.ofLp 1)
    (x.ofLp 0 * y.ofLp 3 + x.ofLp 1 * y.ofLp 2 - x.ofLp 2 * y.ofLp 1 + x.ofLp 3 * y.ofLp 0)
  continuous_mul := by
    refine continuous_toLp_fn _ fun i => ?_
    have fx := fun j => continuous_fst_coord (k := 4) j
    have sy := fun j => continuous_snd_coord (k := 4) j
    fin_cases i
    · exact ((((fx 0).mul (sy 0)).sub ((fx 1).mul (sy 1))).sub ((fx 2).mul (sy 2))).sub
        ((fx 3).mul (sy 3))
    · exact ((((fx 0).mul (sy 1)).add ((fx 1).mul (sy 0))).add ((fx 2).mul (sy 3))).sub
        ((fx 3).mul (sy 2))
    · exact ((((fx 0).mul (sy 2)).sub ((fx 1).mul (sy 3))).add ((fx 2).mul (sy 0))).add
        ((fx 3).mul (sy 1))
    · exact ((((fx 0).mul (sy 3)).add ((fx 1).mul (sy 2))).sub ((fx 2).mul (sy 1))).add
        ((fx 3).mul (sy 0))
  norm_one := by
    have hsq : ‖quatVec 1 0 0 0‖ ^ 2 = 1 := by
      simp [quatVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    nlinarith [norm_nonneg (quatVec 1 0 0 0)]
  norm_sq_mul x y := by
    simp [quatVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    ring
  one_mul x := by ext i; fin_cases i <;> simp [quatVec]
  mul_one x := by ext i; fin_cases i <;> simp [quatVec]

/-- `S³` is an `HSpace` via Hamilton quaternion multiplication. -/
theorem hSpace_sphere_three :
    Nonempty (HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ⟨quatMul.toHSpaceUnitSphere⟩

/-! ## Dimension 8 (`𝕆` Octonions via Cayley–Dickson on `Fin 8`, unit sphere `S⁷`) -/

private def octVec (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![a0, a1, a2, a3, a4, a5, a6, a7]

/-- Cayley–Dickson octonion multiplication `(a, b) * (c, d) = (a*c - d̅*b, d*a + b*c̅)`
on `EuclideanSpace ℝ (Fin 8)`. -/
def octMul : NormedUnitalMul 8 where
  one := octVec 1 0 0 0 0 0 0 0
  mul x y :=
    let x0 := x.ofLp 0; let x1 := x.ofLp 1; let x2 := x.ofLp 2; let x3 := x.ofLp 3
    let x4 := x.ofLp 4; let x5 := x.ofLp 5; let x6 := x.ofLp 6; let x7 := x.ofLp 7
    let y0 := y.ofLp 0; let y1 := y.ofLp 1; let y2 := y.ofLp 2; let y3 := y.ofLp 3
    let y4 := y.ofLp 4; let y5 := y.ofLp 5; let y6 := y.ofLp 6; let y7 := y.ofLp 7
    -- Cayley–Dickson: a=(x0..x3), b=(x4..x7), c=(y0..y3), d=(y4..y7)
    -- real quaternion part: a * c - d̅ * b
    let z0 := (x0 * y0 - x1 * y1 - x2 * y2 - x3 * y3) -
      (y4 * x4 + y5 * x5 + y6 * x6 + y7 * x7)
    let z1 := (x0 * y1 + x1 * y0 + x2 * y3 - x3 * y2) -
      (y4 * x5 - y5 * x4 - y6 * x7 + y7 * x6)
    let z2 := (x0 * y2 - x1 * y3 + x2 * y0 + x3 * y1) -
      (y4 * x6 + y5 * x7 - y6 * x4 - y7 * x5)
    let z3 := (x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0) -
      (y4 * x7 - y5 * x6 + y6 * x5 - y7 * x4)
    -- imaginary quaternion part: d * a + b * c̅
    let z4 := (y4 * x0 - y5 * x1 - y6 * x2 - y7 * x3) +
      (x4 * y0 + x5 * y1 + x6 * y2 + x7 * y3)
    let z5 := (y4 * x1 + y5 * x0 + y6 * x3 - y7 * x2) +
      (-x4 * y1 + x5 * y0 - x6 * y3 + x7 * y2)
    let z6 := (y4 * x2 - y5 * x3 + y6 * x0 + y7 * x1) +
      (-x4 * y2 + x5 * y3 + x6 * y0 - x7 * y1)
    let z7 := (y4 * x3 + y5 * x2 - y6 * x1 + y7 * x0) +
      (-x4 * y3 - x5 * y2 + x6 * y1 + x7 * y0)
    octVec z0 z1 z2 z3 z4 z5 z6 z7
  continuous_mul := by
    refine continuous_toLp_fn _ fun i => ?_
    have fx := fun j => continuous_fst_coord (k := 8) j
    have sy := fun j => continuous_snd_coord (k := 8) j
    fin_cases i <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
      fun_prop
  norm_one := by
    have hsq : ‖octVec 1 0 0 0 0 0 0 0‖ ^ 2 = 1 := by
      simp [octVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    nlinarith [norm_nonneg (octVec 1 0 0 0 0 0 0 0)]
  norm_sq_mul x y := by
    simp [octVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight, Real.norm_eq_abs, sq_abs]
    ring
  one_mul x := by ext i; fin_cases i <;> simp [octVec]
  mul_one x := by ext i; fin_cases i <;> simp [octVec]

/-- Octonion multiplication is not commutative (`e₁ * e₄ ≠ e₄ * e₁`). -/
theorem octMul_not_comm :
    ∃ x y : EuclideanSpace ℝ (Fin 8), octMul.mul x y ≠ octMul.mul y x := by
  let e1 := octVec 0 1 0 0 0 0 0 0
  let e4 := octVec 0 0 0 0 1 0 0 0
  refine ⟨e1, e4, fun h => ?_⟩
  have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp 5) h
  simp [e1, e4, octMul, octVec] at h5
  norm_num at h5

/-- Octonion multiplication is not associative (`(e₁ * e₂) * e₄ ≠ e₁ * (e₂ * e₄)`). -/
theorem octMul_not_assoc :
    ∃ x y z : EuclideanSpace ℝ (Fin 8),
      octMul.mul (octMul.mul x y) z ≠ octMul.mul x (octMul.mul y z) := by
  let e1 := octVec 0 1 0 0 0 0 0 0
  let e2 := octVec 0 0 1 0 0 0 0 0
  let e4 := octVec 0 0 0 0 1 0 0 0
  refine ⟨e1, e2, e4, fun h => ?_⟩
  have h7 := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp 7) h
  simp [e1, e2, e4, octMul, octVec] at h7
  norm_num at h7

/-- `S⁷` is an `HSpace` via Cayley–Dickson octonion multiplication. -/
theorem hSpace_sphere_seven :
    Nonempty (HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1)) :=
  ⟨octMul.toHSpaceUnitSphere⟩

/-- **Reverse direction (`←`) of Adams' theorem**: for `n ∈ {0, 1, 3, 7}`, the
unit sphere `Sⁿ` admits an `HSpace` structure. -/
theorem hSpace_sphere_of_mem {n : ℕ} (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    Nonempty (HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact hSpace_sphere_zero
  · exact hSpace_sphere_one
  · exact hSpace_sphere_three
  · exact hSpace_sphere_seven

end

end LeanEval.Topology.HopfInvariantOne
