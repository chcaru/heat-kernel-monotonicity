/-
Convert from turns to the angular variables of the appendix, including the factor of four.
-/
import PolarHeat.SimplexSigns

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

lemma second_scale (J : V → ℝ) (c : ℝ) (x u v : V) :
    second (fun z => J (c • z)) x u v = c^2 * second J (c • x) u v := by
  have h : fderiv ℝ (fun z => J (c • z)) = c • (fun z => fderiv ℝ J (c • z)) :=
    funext fun _ => fderiv_comp_smul c
  rw [second,h,fderiv_const_smul_field (𝕜 := ℝ) (f := fun z => fderiv ℝ J (c • z)) c,
    Pi.smul_apply,fderiv_comp_smul]
  simp only [smul_apply,smul_eq_mul,second,sq,mul_assoc]

def angular (J : V → ℝ) (x : V) := J ((2*π)⁻¹ • x)

lemma angular_product (a : ι → V) (x : V) :
    angular (unitJac a) x = ∏ i, |sin (⟪a i,x⟫/2)| := by
  apply prod_congr rfl
  intro i _
  rw [real_inner_smul_right]
  congr 2
  field_simp

theorem angular_formula (a : ι → V) (hx : Free (units a) ((2*π)⁻¹ • x)) (u v : V) :
    4 * second (log ∘ angular (unitJac a)) x u v =
      -∑ i, ⟪a i,u⟫ * ⟪a i,v⟫ / sin (⟪a i,x⟫/2)^2 := by
  have he : unitJac a = jac (units a) (fun _ => 1) := by
    funext y
    simp only [unitJac,jac,units,Factor.phase,pow_one]
  rw [he]
  change 4 * second (fun z => (log ∘ jac (units a) (fun _ => 1)) ((2*π)⁻¹ • z)) x u v = _
  rw [second_scale,log_matrix (fun _ => Nat.cast_one (R := ℝ)) hx,matrix_symm,
    ← Finset.sum_neg_distrib,mul_sum,mul_sum,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Factor.weight,Factor.phase,units,real_inner_smul_right]
  rw [show π * ((2*π)⁻¹ * ⟪a i,x⟫) = ⟪a i,x⟫/2 by field_simp]
  field_simp
  ring

end
end PolarHeat.Harmonic
