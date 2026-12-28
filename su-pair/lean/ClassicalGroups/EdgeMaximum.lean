/-
Existence and uniqueness of the optimal edge parameter, and sign on the open segment.
-/
import ClassicalGroups.EdgeConcavity

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
theorem compare_points (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ w ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (g w) w) :
    ∃ v ∈ Set.uIcc x y, f y-f x = g v*(y-x) := by
  have h (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
      (hab : a < b) : ∃ v ∈ Set.Icc a b, f b-f a = g v*(b-a) := by
    have hs := Set.Icc_subset_Icc ha.1 hb.2
    obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope f g hab
      (fun v hv => (hd v (hs hv)).continuousAt.continuousWithinAt)
      (fun v hv => hd v (hs (Set.Ioo_subset_Icc_self hv)))
    exact ⟨v,Set.Ioo_subset_Icc_self hv,((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩
  rcases lt_trichotomy x y with hl|rfl|hu
  · rw [Set.uIcc_of_le hl.le]
    exact h x y hx hy hl
  · exact ⟨x,Set.left_mem_uIcc,by ring⟩
  rw [Set.uIcc_of_ge hu.le]
  obtain ⟨v,hv,he⟩ := h y x hy hx hu
  exact ⟨v,hv,by linarith only [he]⟩

namespace Fine
variable (W : Fine m T z C)
include W

theorem maximum (hw : w ∈ Set.Icc (0:ℝ) 1) (he : variation m T w = 0)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hne : x ≠ w) :
    objective m T x < objective m T w := by
  have h := Set.Icc_subset_Icc hx.1 hw.2
  rcases lt_or_gt_of_ne hne with hl|hu
  · obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope (objective m T)
      (fun y => unit m*exp (height m T y)*variation m T y) hl
      (fun y hy => (W.d_objective (h hy)).continuousAt.continuousWithinAt)
      (fun y hy => W.d_objective (h (Set.Ioo_subset_Icc_self hy)))
    have hp := W.decreasing (h (Set.Ioo_subset_Icc_self hv)) hw hv.2
    rw [he] at hp
    apply sub_pos.mp
    rw [← (eq_div_iff (sub_pos.mpr hl).ne').mp hv']
    have := W.u_pos
    exact mul_pos (by positivity) (sub_pos.mpr hl)
  have hi := Set.Icc_subset_Icc hw.1 hx.2
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope (objective m T)
    (fun y => unit m*exp (height m T y)*variation m T y) hu
    (fun y hy => (W.d_objective (hi hy)).continuousAt.continuousWithinAt)
    (fun y hy => W.d_objective (hi (Set.Ioo_subset_Icc_self hy)))
  have hn := W.decreasing hw (hi (Set.Ioo_subset_Icc_self hv)) hv.1
  rw [he] at hn
  apply sub_neg.mp
  rw [← (eq_div_iff (sub_pos.mpr hu).ne').mp hv']
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos W.u_pos (exp_pos _)) hn)
    (sub_pos.mpr hu)

theorem positive (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    0 < radial m T (w/m) := by
  have hi := Set.Ioo_subset_Icc_self hw
  have hn : gradient m T w < 0 := by linarith [(W.strict_v hi).2,hw.1]
  have hp : 0 < radial m T (w/m)/K m T (w/m) := by
    rw [W.normalized hi]
    exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hw.2) hn)
      (Nat.cast_pos.mpr W.rank)
  rwa [lt_div_iff₀ (W.value hi),zero_mul] at hp

end Fine
end
end HeatKernel.FirstFoot.Layer
