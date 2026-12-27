/-
Pinning at all lower zeros throughout the open edge, independently of any probability law.
-/
import FirstFoot.MixedCancel

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {Y : Jets.Path m} {y t : ℝ}

def Common (Y : Jets.Path m) := Products Y 0 (lower m) (common m m)

theorem common_exists (hm : 0 < m) : ∃ Y : Jets.Path m, Common Y := by
  obtain ⟨Y,hy⟩ := (DualHeat.all_turns hm
    (DualHeat.rotor_ne (y := 1/3) (by norm_num) (by norm_num)) 0).product hm (positive_common _ _ _)
  refine ⟨Y,?_⟩
  simpa only [Nat.cast_zero,zero_mul,bank,Common,lower] using!
    hy.rays (τ := m) (.inr rfl)

theorem Common.spec (h : Common Y) (ht : 0 < t) (hm : 0 < m) : Lower m t (Y.X t) := by
  have hy := DualHeat.all_turns hm (DualHeat.rotor_ne (y := 1/3) (by norm_num) (by norm_num)) 0
  apply (lower_iff (ht := ht) hy hm).mpr
  obtain ⟨u,hu,hH⟩ := h.ordinary t ht
  refine ⟨Y.row t ht,u,hu.ne',?_⟩
  apply coefficient_unique _ _ _ _ _ _ (rapid_smul (law_rapid _ _) _)
  intro x
  rw [value_scale,Nat.cast_zero,zero_mul,bank]
  rw [show common m (m+1) = lower m by rfl,hH]
  unfold Wronskians.value canon
  ring

theorem product_exists (hm : 0 < m) (hy : 0 < y) (hu : y < 1) :
    ∃ X : Jets.Path (m+1), Product X m 1 m y := by
  obtain ⟨X,hX⟩ := DualHeat.two_turn_product hm (DualHeat.rotor_ne hy hu) 1
  refine ⟨X,product_drop ?_⟩
  intro t ht
  obtain ⟨b,_,he⟩ := (hX t ht).product
  refine ⟨b,?_,he⟩
  have hp := Edge.middle_positive hm ht hy hu 0
  change (coefficients m 1 (m+2) ht 0).f y = b • ((X.tail ht).law 0).mass at he
  rw [coefficient_period] at he
  rw [middle,he,Pi.smul_apply,smul_eq_mul] at hp
  exact pos_of_mul_pos_left hp (((X.tail ht).law 0).positive _)

def slopeAt (Y : Jets.Path m) (t y : ℝ) (i : ℤ) :=
  Jets.drift (Y.X t) i - 1 + Y.v t i/2 - y

theorem Common.at_site (h : Common Y) (ht : 0 < t) (hm : 0 < m) (hy : 0 < y) (hu : y < 1)
    (c : ℝ) (i : ℤ) :
    ∃ a, 0 < a ∧ Evaluates (Y.X t i-c) (P m ht c y) a ∧
      Evaluates (Y.X t i-c) (D (P m ht c y)) (a*slopeAt Y t y i) := by
  obtain ⟨X,hX⟩ := product_exists hm hy hu
  have hA : Products X y (bank m m y 1) (upper m y) := by
    simpa only [Nat.cast_one,one_mul,upper] using! hX.rays (τ := m+1) (.inl rfl)
  have he := ((Wronskians.lower hm hA h).coupled.dynamics (by norm_num) i ht).1
  have hh : slopeAt Y t y i = ((X.tail ht).law (Y.X t i)).mean := by
    rw [slopeAt,he]
    ring
  obtain ⟨_,hp⟩ := hX.opposite (τ := m+1) (.inl rfl) ht c
  rw [P,A,hp,hh]
  exact eval_base (X.row t ht) ht c (Y.X t i)

end Mixed

end
end HeatKernel.FirstFoot
