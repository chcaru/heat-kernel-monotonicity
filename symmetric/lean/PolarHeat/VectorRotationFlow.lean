/-
Exact rotation of vectors on a two-dimensional invariant plane.
-/
import PolarHeat.AdjointRotation
import PolarHeat.SkewMatrixFlow

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

theorem flow_solution (A : Op H) (f : ℝ → H) (h : ∀ s, HasDerivAt f (A (f s)) s) (t : ℝ) :
    flow A t (f 0) = f t := by
  let g (s : ℝ) := flow A (-s) (f s)
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have hl : HasDerivAt (fun u => flow A (-u)) (-(flow A (-s)*A)) s := by
      simpa [Function.comp_def] using (tangent A (-s)).scomp s (hasDerivAt_id' s).neg
    have hh := hl.clm_apply (h s)
    rw [_root_.neg_apply,mul_apply_eq_comp,neg_add_cancel] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 0 t
  have ht : f 0 = flow A (-t) (f t) := by simpa [g] using he
  rw [ht,← mul_apply_eq_comp,MatrixFlow.reverse,one_apply_eq_self]

theorem rotate_vectors {A : Op H} {x y : H} {r : ℝ}
    (hx : A x = r • y) (hy : A y = -(r • x)) (t : ℝ) :
    flow A t x = Real.cos (t*r) • x + Real.sin (t*r) • y := by
  let f := fun s : ℝ => Real.cos (s*r) • x + Real.sin (s*r) • y
  have hf (s) : HasDerivAt f (A (f s)) s := by
    have hd : HasDerivAt (fun u : ℝ => u*r) r s := by
      simpa using (hasDerivAt_id' s).mul_const r
    have he := (hd.cos.smul_const x).add (hd.sin.smul_const y)
    rw [show f s = _ from rfl,map_add,map_smul,map_smul,hx,hy,
      smul_neg,smul_smul,smul_smul,← neg_smul,← neg_mul,add_comm]
    exact he
  simpa [f] using flow_solution A f hf t

end CartanMatrix
end
end PolarHeat
