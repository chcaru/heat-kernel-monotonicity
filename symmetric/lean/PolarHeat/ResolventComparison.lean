/-
The maximum principle makes each backward step expansive on its domain.
-/
import PolarHeat.LaplacianDomain
import PolarHeat.IntrinsicMaximum

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [Nonempty X]

variable {h : ℝ}

theorem below (hh : 0 ≤ h) (u : domain E X) (x : X) :
    u.val x ≤ ‖backward E X h u‖ := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty u.val.continuous.continuousOn
  have hd := laplacian_nonpos (E:=E) (f:=u.val) u.property (hy.isLocalMax (by simp))
  refine (hy (Set.mem_univ x)).trans (le_trans ?_
    ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
      ((backward E X h u).norm_coe_le_norm y))))
  rw [backward_apply]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hh hd]

theorem expansive (hh : 0 ≤ h) (u : domain E X) :
    ‖u‖ ≤ ‖backward E X h u‖ := by
  change ‖u.val‖ ≤ _
  apply (u.val.norm_le (norm_nonneg _)).mpr
  intro x
  rw [Real.norm_eq_abs,abs_le,neg_le]
  have e := below hh (-u) x
  rw [map_neg,norm_neg] at e
  exact ⟨e,below hh u x⟩

theorem injective (hh : 0 ≤ h) : Function.Injective (backward E X h) := by
  intro u v e
  have hu := expansive hh (u-v)
  rw [map_sub,e,sub_self,norm_zero] at hu
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hu)

end
end PolarHeat.Riemann.Diffusion
