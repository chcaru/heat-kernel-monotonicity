/-
Strict increase of the trigonometric threshold and its sole zero after subtracting one.
-/
import PolarHeat.CommonPartial
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

namespace Full

lemma slope_sin {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ π) :
    sin y/y < sin x/x := by
  have hp := hx.trans hxy
  have he := strictConcaveOn_sin_Icc.2 (x := 0) (y := y) ⟨le_rfl,pi_pos.le⟩ ⟨hp.le,hy⟩
    hp.ne (show 0 < 1-x/y from sub_pos.mpr ((div_lt_one hp).mpr hxy))
    (div_pos hx hp) (sub_add_cancel ..)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,sin_zero,mul_zero,
    zero_add,zero_add,div_mul_cancel₀ _ hp.ne'] at he
  rw [lt_div_iff₀ hx]
  convert! he using 1
  ring

lemma angle_range (hn : 2 ≤ n) : π/(2*n) ∈ Set.Ioo (0:ℝ) π := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (0:ℝ) < n := by linarith
  exact ⟨by positivity,div_lt_self pi_pos (by linarith)⟩

lemma threshold_strict {k : ℕ} (hn : 2 ≤ n) (hk : n < k) : threshold n < threshold k := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hk' : (n:ℝ) < k := by exact_mod_cast hk
  have hq := hp.trans hk'
  obtain ⟨hx,hx'⟩ := angle_range (n := k) (by omega)
  obtain ⟨hy,hy'⟩ := angle_range hn
  have hxy : π/(2*k) < π/(2*n) :=
    div_lt_div_of_pos_left pi_pos (by positivity) (by linarith)
  have h := slope_sin hx hxy hy'.le
  rw [div_div_eq_mul_div,div_div_eq_mul_div,div_lt_div_iff_of_pos_right pi_pos] at h
  have hm := mul_lt_mul_of_pos_left h (show 0 < (n:ℝ)-1 by linarith)
  have ht := mul_pos (sub_pos.mpr hk') (sin_pos_of_pos_of_lt_pi hx hx')
  unfold threshold
  apply lt_of_mul_lt_mul_left _ hp.le
  nlinarith

lemma threshold_three : threshold 3 = 1 := by
  norm_num [threshold,sin_pi_div_six]

lemma common_zero (hn : 2 ≤ n) : common n = 0 ↔ n = 3 := by
  obtain ⟨hl,hu⟩ := gap_range hn
  have h := sin_pos_of_pos_of_lt_pi (show 0 < 2*π*gap n by positivity)
    (by nlinarith [mul_lt_mul_of_pos_left hu pi_pos])
  rw [common,mul_eq_zero,or_iff_right (neg_ne_zero.mpr (by positivity))]
  constructor
  · intro he
    rcases lt_trichotomy n 3 with ht|ht|ht
    · linarith [threshold_strict hn ht,threshold_three]
    · exact ht
    linarith [threshold_strict (by decide) ht,threshold_three]
  rintro rfl
  rw [threshold_three];ring

end Full

end
end PolarHeat.ClassicalType
