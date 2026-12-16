# Hopf Invariant One (`S⁰, S¹, S³, S⁷` H-spaces & Adams–Atiyah Core) in Lean 4

A zero-`sorry` Lean 4 formalization of the **normed division algebra side (`←`)**, the **Adams–Atiyah 2-adic & algebraic core**, and a **functorial complex K-theory reduction (`→` and `↔`)** for the theorem `hSpace_sphere_iff`: *the unit sphere $S^n$ is an H-space if and only if $n \in \{0, 1, 3, 7\}$.*

## Scope & Architecture

| Module | Status | Contents |
|---|---|---|
| [`LeanEval/Topology/Hopf/Octonions.lean`](LeanEval/Topology/Hopf/Octonions.lean) | **Unconditional, zero-`sorry`** | `NormedUnitalMul`, `NormedUnitalMul.toHSpaceUnitSphere`, `realMul` ($S^0$), `complexMul` ($S^1$), `quatMul` ($S^3$, Euler 4-square identity), Cayley–Dickson `octMul` ($S^7$, Degen 8-square identity, `octMul_not_comm`, `octMul_not_assoc`), and `hSpace_sphere_of_mem` |
| [`LeanEval/Topology/Hopf/AdamsAtiyah.lean`](LeanEval/Topology/Hopf/AdamsAtiyah.lean) | **Unconditional, zero-`sorry`** | Complete 2-adic Lifting-the-Exponent proof `two_pow_dvd_three_pow_sub_one_iff` ($2^t \mid 3^t - 1 \iff t \in \{1, 2, 4\}$), `AdamsConeAlgebra`, `adams_atiyah_algebraic` ($\psi_2 \circ \psi_3 = \psi_3 \circ \psi_2$ + $\psi_2(x) \equiv x^2 \pmod 2$), and `even_sphere_kunneth_contradiction` |
| [`LeanEval/Topology/Hopf/KTheoryInterface.lean`](LeanEval/Topology/Hopf/KTheoryInterface.lean) | **Conditional reduction** | `ComplexKTheoryForHopf` axioms (contravariant homotopy functor, Bott/Künneth ring structure of $S^{2m} \times S^{2m}$, Hopf mapping-cone `AdamsConeAlgebra`), proving `even_sphere_not_hSpace` and `odd_sphere_hSpace_imp` |
| [`LeanEval/Topology/HopfInvariantOne.lean`](LeanEval/Topology/HopfInvariantOne.lean) | Top-level entry point | Exports `hSpace_sphere_of_mem`, `hSpace_sphere_imp_of_kTheory`, and `hSpace_sphere_iff_of_kTheory` |

> **Honesty note:** Because Mathlib (`fc4f59e5`) does not yet formalize complex topological K-theory $K^0$, Bott periodicity, Adams operations $\psi^k$, or the Hopf construction on $S^n \times S^n$, the forward direction (`→`) is proven cleanly **modulo `ComplexKTheoryForHopf`**, while the reverse direction (`←`) and the Adams–Atiyah 2-adic/ring core are **100% unconditional**.

## Local Verification

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
lake build
printf 'import LeanEval\n#print axioms LeanEval.Topology.HopfInvariantOne.hSpace_sphere_of_mem\n#print axioms LeanEval.Topology.HopfInvariantOne.two_pow_dvd_three_pow_sub_one_iff\n#print axioms LeanEval.Topology.HopfInvariantOne.adams_atiyah_algebraic\n#print axioms LeanEval.Topology.HopfInvariantOne.hSpace_sphere_iff_of_kTheory\n' | lake env lean --stdin
```

All theorems depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
