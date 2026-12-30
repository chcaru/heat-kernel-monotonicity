/-
Compactness of an open simply connected source rules out any positive-dimensional flat torus factor.
-/
import PolarHeat.CompactSource
import PolarHeat.MetricRectangle
import PolarHeat.TorusAtlas

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

open Function
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Λ : Submodule ℤ V}

theorem CompactSource.no_torus [DiscreteTopology Λ] (h : CompactSource (Flat Λ)) (x : V) :
    x = 0 := by
  haveI := (h.up (Riemann.Torus.projection Λ) (QuotientAddGroup.mk'_surjective _)).compact
  obtain ⟨a,-,ha⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := V))
    continuous_norm.continuousOn
  have ht : ‖(2:ℝ) • a‖ ≤ ‖a‖ := ha (mem_univ ((2:ℝ) • a))
  rw [norm_smul,Real.norm_of_nonneg two_pos.le] at ht
  exact norm_eq_zero.mp (by linarith [show ‖x‖ ≤ ‖a‖ from ha (mem_univ x),norm_nonneg x])

theorem Rectangle.compact_fst (p : Rectangle X A B) (h : CompactSource X) :
    CompactSource A := by
  let f := fun x => (p.e x).1
  have hc : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) (f := f)
    (by simpa [f] using p.fst_le)).continuous
  refine h.image hc (IsOpenMap.of_sections fun x => ?_)
  let g := fun a => p.e.symm (a,(p.e x).2)
  have hi : Isometry g := by
    rw [isometry_iff_dist_eq]
    intro a b
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,p.square]
    simp [g]
  exact ⟨g,hi.continuous.continuousAt,p.e.symm_apply_apply x,fun a =>
    congrArg Prod.fst (p.e.apply_symm_apply _)⟩

end
end PolarHeat
