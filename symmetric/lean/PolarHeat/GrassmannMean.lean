/-
The mean is a fixed vector, so in dimension greater than one it vanishes.
-/
import PolarHeat.GrassmannAverage

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

open InnerProductSpace Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Orbit
variable (p : Orbit V)

theorem mean (hn : 1 < finrank ℝ V) : ∫ g, p.f g ∂probability = 0 := by
  let m := ∫ g, p.f g ∂probability
  have hf : ∀ g, p.act g m = m := fun g => by
    refine ((p.act g).toContinuousLinearMap.integral_comp_comm (integrable p.cont)).symm.trans ?_
    exact (integral_congr_ae (Filter.Eventually.of_forall (p.moves g))).trans (left p.f g)
  have ht : ∀ g, ∀ v ∈ ℝ ∙ m, p.act g v ∈ ℝ ∙ m := by
    intro g v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul,hf]
    exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩
  change m = 0
  by_contra he
  rcases p.irreducible _ ht with e|e
  · have h : m ∈ ℝ ∙ m := Submodule.mem_span_singleton_self m
    rw [e] at h
    exact he h
  have h := finrank_span_singleton (K := ℝ) he
  rw [e,finrank_top] at h
  exact (ne_of_gt hn) h

theorem centered (hn : 1 < finrank ℝ V) (v : V) :
    ∫ g, ⟪p.f g,v⟫ ∂probability = 0 := by
  simp_rw [real_inner_comm v]
  rw [integral_inner (integrable p.cont),p.mean hn,inner_zero_right]

end Orbit

end
end PolarHeat.Grassmann
