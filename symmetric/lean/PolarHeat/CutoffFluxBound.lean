/-
The boundary derivative stays uniformly bounded without any separation condition at corners.
-/
import PolarHeat.TubeFluxBound

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

def Tangent (W : Finset (Mirror V)) (A : V → V) :=
  ∀ w ∈ W, ∀ y, ⟪w.n,y⟫ = w.cut → ⟪w.n,A y⟫ = 0

lemma mask_bound (hc : IsCompact S) (ha : LocallyLipschitz A) (hh : Tangent W A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ∀ t : ℝ, |fderiv ℝ (mask W t) x (A x)| ≤ B := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,fun x _ t => ?_⟩
    unfold mask
    simp
  | @insert w W hw ih =>
    obtain ⟨B,hB,hb⟩ := ih (fun u hu => hh u (mem_insert_of_mem hu))
    obtain ⟨C,hC,hc'⟩ := tube_bound hc ha (hh w (mem_insert_self ..))
    refine ⟨C+B,by positivity,fun x hx t => ?_⟩
    have he : mask (insert w W) t = fun y => tube w t y * mask W t y := by
      funext y; rw [mask,prod_insert hw]; rfl
    rw [he,fderiv_fun_mul ((tube_smooth w t).differentiable (by simp) x)
      ((mask_smooth W t).differentiable (by simp) x),_root_.add_apply,_root_.smul_apply,
      _root_.smul_apply,smul_eq_mul,smul_eq_mul,add_comm C]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (show 0 ≤ tube w t x from smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans (hb x hx t)
    rw [abs_mul,abs_of_nonneg (mask_range W t x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mask_range W t x).2).trans (hc' x hx t)

end
end PolarHeat.Chamber
