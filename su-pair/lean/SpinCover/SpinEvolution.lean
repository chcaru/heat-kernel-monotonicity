/-
Polynomial heat evolution by finite-dimensional operator exponentiation.
-/
import SpinCover.SpinDual

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

variable {m : ℕ} {a : Frame n} {u : ℝ → Space n}

theorem vector_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ → E} {v : E} {s : ℝ}
    (h : ∀ l : Module.Dual ℝ E, HasDerivAt (fun t => l (f t)) (l v) s)
    (A : E →ₗ[ℝ] Space n) : HasDerivAt (fun t => A (f t)) (A v) s := by
  let b := Module.finBasis ℝ E
  have hd := HasDerivAt.fun_sum (u := univ) (fun i _ =>
    (h (b.coord i)).smul_const (b i))
  simp only [Module.Basis.coord_apply,b.sum_repr] at hd
  exact A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd

theorem uniform_deriv {f : ℝ → Level n m} {v : Level n m} {s : ℝ}
    (h : ∀ g, HasDerivAt (fun t => (f t).val g) (v.val g) s)
    (A : Level n m →ₗ[ℝ] Space n) : HasDerivAt (fun t => A (f t)) (A v) s :=
  vector_derivative (f:=f) (v:=v) (dual_deriv h) A

structure Flow (a : Frame n) (m : ℕ) (u : ℝ → Space n) : Prop where
  mem : ∀ t, u t ∈ tower n m
  time : ∀ t g, HasDerivAt (fun s => u s g) (a.lap (u t) g) t

theorem exp_solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : Module.End ℝ E) (x : E) :
    ∃ U : ℝ → E, U 0 = x ∧ ∀ (t : ℝ) (l : Module.Dual ℝ E),
      HasDerivAt (fun s => l (U s)) (l (B (U t))) t := by
  letI := FiniteDimensional.complete ℝ E
  let A := LinearMap.toContinuousLinearMap B
  let U (t : ℝ) := NormedSpace.exp (t • A) x
  refine ⟨U,?_,fun t l => ?_⟩
  · simp only [U,zero_smul,NormedSpace.exp_zero,one_apply_eq_self]
  have h : HasDerivAt U (B (U t)) t :=
    (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  exact l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

theorem flow_exists (a : Frame n) {f : Space n} (hf : f ∈ tower n m) :
    ∃ u : ℝ → Space n, Flow a m u ∧ u 0 = f := by
  obtain ⟨U,h0,h⟩ := exp_solution (E := Level n m) (a.op m) ⟨f,hf⟩
  refine ⟨fun t => (U t).val, ⟨fun t => (U t).property,?_⟩,congrArg Subtype.val h0⟩
  intro t g
  rw [← a.op_val (U t)]
  exact h t (atPoint m g)

namespace Flow

theorem deriv (h : Flow a m u) (t : ℝ) : HasDerivAt u (a.lap (u t)) t :=
  (uniform_deriv (f := fun s => ⟨u s,h.mem s⟩) (v := ⟨_,a.lap_mem (h.mem t)⟩) (h.time t) (tower n m).subtype)

theorem cont (h : Flow a m u) : Continuous u :=
  continuous_iff_continuousAt.mpr fun t => (h.deriv t).continuousAt

theorem joint (h : Flow a m u) : Continuous (fun p : ℝ × GroupEl n => u p.1 p.2) :=
  (h.cont.comp continuous_fst).eval continuous_snd

theorem lap_cont (h : Flow a m u) : Continuous (fun t => a.lap (u t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hd := uniform_deriv (f := fun s => ⟨u s,h.mem s⟩)
    (v := ⟨_,a.lap_mem (h.mem t)⟩) (h.time t) ((tower n m).subtype.comp (a.op m))
  have hc := hd.continuousAt
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,a.op_val] at hc
  exact hc

end Flow
end
end HeatKernel.Spin
