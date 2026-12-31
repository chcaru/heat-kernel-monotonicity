/-
The coordinate functions on the unit sphere and the probability mean on continuous functions.
-/
import PolarHeat.RoundHaarLaw

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

variable [Nontrivial V]

abbrev dimR (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℝ :=
  finrank ℝ V

omit [MeasurableSpace V] [BorelSpace V] in
lemma dim_pos (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] : 0 < dimR V := by
  exact_mod_cast (Module.finrank_pos (R := ℝ) (M := V))

def Xc : V →ₗ[ℝ] C(S V,ℝ) where
  toFun u := ⟨fun x => ⟪u,x.val⟫,continuous_const.inner continuous_subtype_val⟩
  map_add' u v := by ext1 x; exact inner_add_left _ _ _
  map_smul' r u := by ext1 x; exact real_inner_smul_left _ _ _

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] in
@[simp] lemma Xc_apply (u : V) (x : S V) : Xc u x = ⟪u,x.val⟫ := rfl

def mean : C(S V,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂uniform V
  map_add' f g := integral_add (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  map_smul' c f := integral_smul c f

@[simp] lemma mean_one : mean (V:=V) 1 = 1 := by
  change (∫ _ : S V, (1:ℝ) ∂uniform V) = 1
  simp

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
lemma norm_sum : ∑ i, (Xc (stdOrthonormalBasis ℝ V i))^2 = 1 := by
  ext1 x
  rw [ContinuousMap.sum_apply]
  simp only [ContinuousMap.pow_apply,Xc_apply]
  rw [OrthonormalBasis.sum_sq_inner_right,unit]
  exact one_pow _

end
end PolarHeat.Round.Harmonics
