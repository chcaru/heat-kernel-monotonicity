/-
Orthogonal coordinates and the dimension of their span.
-/
import PolarHeat.Frame

open Filter Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {f : ι → V}

omit [Fintype ι] in
theorem Frame.independent (d : Frame f) : LinearIndependent ℝ f := by
  classical
  refine linearIndependent_iff'.2 fun t g h i hi => ?_
  have hh := congrArg (fun v => ⟪f i,v⟫) h
  simp only [inner_sum,real_inner_smul_right,inner_zero_right] at hh
  rw [Finset.sum_eq_single_of_mem i hi (by
    intro j _ hji
    rw [d.ortho i j hji.symm,mul_zero]),real_inner_self_eq_norm_sq] at hh
  exact (mul_eq_zero.mp hh).resolve_right (d.pos i).ne'

theorem Frame.rank [FiniteDimensional ℝ V] (d : Frame f) (h : space f = ⊤) :
    finrank ℝ V = Fintype.card ι := by
  have he := finrank_span_eq_card d.independent
  rwa [← space,h,finrank_top] at he

end
end PolarHeat
