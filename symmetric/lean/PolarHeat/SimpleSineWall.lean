/-
Each sine denominator has a simple normal zero and a smooth affine retraction onto the wall.
-/
import PolarHeat.SmoothFlat

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Stratum
variable {f g : V → ℝ}

variable {r : Factor V}

lemma simple_sine (hr : r.a ≠ 0) (hx : r.Singular x) :
    D r.a (fun y => sin (r.phase y)) x ≠ 0 := by
  have hd : HasDerivAt (fun t : ℝ => r.phase (x + t • r.a))
      (π * ‖r.a‖ ^ 2) 0 := by
    simp only [Factor.phase,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (‖r.a‖^2)).const_add
      ⟪r.a,x⟫).const_mul π
  have he := (fixed_line (f := fun y => sin (r.phase y))
    (x := x) (by change DifferentiableAt ℝ (fun y => sin (π * innerSL ℝ r.a y)) _; fun_prop) r.a).unique hd.sin
  rw [D,he,zero_smul,add_zero]
  have hh := sin_sq_add_cos_sq (r.phase x)
  have hc : cos (r.phase x) ≠ 0 := by
    intro hz
    rw [show sin (r.phase x) = 0 from hx,hz] at hh
    norm_num at hh
  exact mul_ne_zero hc (mul_ne_zero pi_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hr)))

lemma sine_projection (hr : r.a ≠ 0) (hx : r.Singular x) :
    ∃ p : V → V, ContDiff ℝ ∞ p ∧ p x = x ∧
      ∀ y, sin (r.phase (p y)) = 0 ∧ ∃ t : ℝ, y - p y = t • r.a := by
  let c := fun y => ⟪r.a,y-x⟫ / ‖r.a‖^2
  let p := fun y => y - c y • r.a
  refine ⟨p,by
    change ContDiff ℝ ∞ (fun y => y - (innerSL ℝ r.a (y-x) / ‖r.a‖^2) • r.a)
    fun_prop,by simp [p,c],fun y => ⟨?_,c y,sub_sub_cancel ..⟩⟩
  have he : ⟪r.a,p y⟫ = ⟪r.a,x⟫ := by
    simp only [p,c,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hr)),sub_sub_cancel]
  rw [Factor.phase,he]
  exact hx
end
end PolarHeat.Harmonic
