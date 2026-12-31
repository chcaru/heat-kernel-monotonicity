/-
Interior cutoffs converge to the chamber indicator. Both value and first derivative vanish on the boundary and exterior.
-/
import PolarHeat.TransitionBand

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

def mask (W : Finset (Mirror V)) (t : ℝ) (x : V) := ∏ w ∈ W, tube w t x

lemma mask_smooth (W : Finset (Mirror V)) (t : ℝ) : ContDiff ℝ ∞ (mask W t) :=
  by
    classical
    unfold mask
    induction W using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (1:ℝ)) : ContDiff ℝ ∞ (fun _ : V => (1:ℝ)))
    | @insert a W ha ih =>
      simpa only [prod_insert ha] using (tube_smooth a t).mul ih

lemma mask_range (W : Finset (Mirror V)) (t : ℝ) (x : V) :
    mask W t x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg (fun _ _ => smoothTransition.nonneg _),prod_le_one
    (fun _ _ => smoothTransition.nonneg _) (fun _ _ => smoothTransition.le_one _)⟩

lemma mask_zero (ht : 0 ≤ t) (hx : ¬InteriorPoint (W : Set (Mirror V)) x) :
    mask W t x = 0 := by
  simp only [InteriorPoint,Finset.mem_coe,not_forall,not_lt] at hx
  obtain ⟨w,hw,hh⟩ := hx
  exact prod_eq_zero hw (smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hh)))

lemma mask_out (ht : 0 ≤ t) (hx : ¬InteriorPoint (W : Set (Mirror V)) x) :
    fderiv ℝ (mask W t) x = 0 := by
  have hm : IsLocalMin (mask W t) x :=
    Eventually.of_forall fun y => (mask_zero ht hx).le.trans (mask_range W t y).1
  exact hm.fderiv_eq_zero

end
end PolarHeat.Chamber
