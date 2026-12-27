/-
A scalar no-contact argument away from the singular endpoint. A
nonnegative convex function with locally bounded acceleration divided
by height cannot vanish once and then become positive.
-/
import FirstFoot.FamilyBarrier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

theorem no_contact {w v f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hd : ∀ t, 0 < t → HasDerivAt w (v t) t)
    (hd' : ∀ t, 0 < t → HasDerivAt v (f t) t)
    (hw : ∀ t, 0 < t → 0 ≤ w t)
    (hf : ∀ t, 0 < t → 0 ≤ f t)
    (hbnd : ∀ b, a ≤ b → ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, f t ≤ C*w t)
    (hterminal : ∃ b, a ≤ b ∧ 0 < w b) : 0 < w a := by
  refine lt_of_le_of_ne (hw a ha) fun he => ?_
  have hmin : IsLocalMin w a := by
    filter_upwards [lt_mem_nhds ha] with t ht
    exact he.ge.trans (hw t ht)
  have hv := hmin.hasDerivAt_eq_zero (hd a ha)
  obtain ⟨b,hab,hb⟩ := hterminal
  obtain ⟨C,hC,hbnd⟩ := hbnd b hab
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) := ha.trans_le ht.1
  have hv' : MonotoneOn v (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f) (convex_Icc _ _)
    · exact fun t ht => (hd' t (hpos t ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (hd' t (hpos t (interior_subset ht))).hasDerivWithinAt
    · exact fun t ht => hf t (hpos t (interior_subset ht))
  have hnv (t) (ht : t ∈ Set.Icc a b) : 0 ≤ v t :=
    hv.ge.trans (hv' (Set.left_mem_Icc.mpr hab) ht ht.1)
  let U := fun t => (w t+v t)*exp (-(1+C)*t)
  let V := fun t => ((v t+f t)-(1+C)*(w t+v t))*exp (-(1+C)*t)
  have hu (t) (ht : t ∈ Set.Icc a b) : HasDerivAt U (V t) t := by
    have he := ((hasDerivAt_id' t).const_mul (-(1+C))).exp
    apply (((hd t (hpos t ht)).fun_add (hd' t (hpos t ht))).mul he).congr_deriv
    unfold V
    ring
  have hmono : AntitoneOn U (Set.Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := V) (convex_Icc _ _)
    · exact fun t ht => (hu t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hu t (interior_subset ht)).hasDerivWithinAt
    intro t ht
    have ht' := interior_subset ht
    exact mul_nonpos_of_nonpos_of_nonneg (by
      linarith only [hw t (hpos t ht'), hbnd t ht', mul_nonneg hC (hnv t ht')])
      (exp_pos _).le
  have hh := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hn := add_pos_of_pos_of_nonneg hb (hnv b (Set.right_mem_Icc.mpr hab))
  have hp : 0 < U b := mul_pos hn (exp_pos _)
  have hz : U a = 0 := by simp [U, ← he,hv]
  exact hp.not_ge (hh.trans_eq hz)

end
end HeatKernel.FirstFoot
