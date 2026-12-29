/-
Trace invariance and the chain rule under orthogonal changes of coordinates.
-/
import PolarHeat.PolarEquation

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


variable {ι κ : Type} [Fintype ι] [Fintype κ] {f : V → ℝ}

/-- Expand in one slot and collapse in the other. -/
theorem trace_invariant (B : V →L[ℝ] V →L[ℝ] ℝ) (e : OrthonormalBasis ι ℝ V)
    (d : OrthonormalBasis κ ℝ V) : ∑ i, B (e i) (e i) = ∑ j, B (d j) (d j) := by
  calc
    _ = ∑ i, ∑ j, ⟪d j,e i⟫ * B (e i) (d j) := by
      refine sum_congr rfl fun i _ => ?_
      have h := congrArg (B (e i)) (d.sum_repr (e i))
      simpa only [map_sum,map_smul,smul_eq_mul,OrthonormalBasis.repr_apply_apply] using h.symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have h := congrArg (fun v => B v (d j)) (e.sum_repr (d j))
      simpa only [map_sum,map_smul,_root_.sum_apply,
        smul_apply,smul_eq_mul,OrthonormalBasis.repr_apply_apply,
        real_inner_comm (d j)] using h

variable (T : V ≃ₗᵢ[ℝ] V)

lemma rotate_gradient (hf : Differentiable ℝ f) (x v : V) :
    fderiv ℝ (f ∘ T) x v = fderiv ℝ f (T x) (T v) := by
  have he := fixed_line (hf (T x)) (T v)
  simp_rw [← map_smul, ← map_add] at he
  exact (fixed_line ((hf.comp T.differentiable) x) v).unique he

lemma rotate_hessian (hf : ContDiff ℝ 2 f) (x v : V) :
    second (f ∘ T) x v v = second f (T x) (T v) (T v) := by
  have he := fixed_second (hf.comp T.contDiff) x v v
  simp_rw [rotate_gradient T (hf.differentiable (by norm_num)),map_add,map_smul] at he
  exact he.unique (fixed_second hf _ _ _)

lemma rotate_trace (hf : ContDiff ℝ 2 f) (b : OrthonormalBasis ι ℝ V) (x : V) :
    ∑ i, second (f ∘ T) x (b i) (b i) = ∑ i, second f (T x) (b i) (b i) := by
  simp_rw [rotate_hessian T hf]
  exact trace_invariant (fderiv ℝ (fderiv ℝ f) (T x)) (b.map T) b
end
end PolarHeat.PDE
