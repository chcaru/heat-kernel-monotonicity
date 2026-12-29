/-
Pairwise spacing formula for the type A dispersion, including the flat case.
-/
import PolarHeat.CenteredSpacing
import PolarHeat.TypeAFoot
import PolarHeat.SpectralMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic Spacing


structure Weights (r m : ℝ) (e : Fin n → V) (R : ι → Factor V) : Prop extends Frame r e where
  mult : 0 ≤ m
  roots : ∀ g : V → ℝ, Function.Even g → g 0 = 0 →
    mass R g = m/2 * ∑ i, ∑ j, g (root r e i j)

def projection (e : Fin n → V) (x : V) (i) := ⟪e i,x⟫

def minimum (n : ℕ) (r m : ℝ) := ((n:ℝ)-1)*(1/n+m/2)/r

namespace Frame

variable (h : Frame r e)
include h

lemma centered (x : V) : ∑ i, projection e x i = 0 := by
  simp_rw [projection,h.value,← mul_sum,h.coord_sum,mul_zero]

lemma scale (x : V) : quadratic (projection e x) = 2*n*(r*‖x‖^2) := by
  rw [expansion,h.centered,← real_inner_self_eq_norm_sq,h.pairing]
  simp_rw [projection,h.value,mul_pow,sq (atIndex r e x _),← mul_sum]
  ring

lemma spread (hx : x ≠ 0) : ∃ i j, projection e x i ≠ projection e x j := by
  by_contra! ha
  have hz : quadratic (projection e x) = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [ha i j];simp
  rw [h.scale] at hz
  exact (by have := h.pos; have := h.size; have := norm_pos_iff.mpr hx; positivity :
    0 < 2*(n:ℝ)*(r*‖x‖^2)).ne' hz

lemma vector (i) : projection e (rescale r (e i)) = spike i := by
  ext1 u
  rw [projection,real_inner_comm]
  exact h.gram _ _

lemma spike_nonzero (i) : rescale r (e i) ≠ 0 := by
  intro hz
  have hi := h.gram i i
  rw [atIndex,hz,inner_zero_left,if_pos rfl] at hi
  have ht : 1/(n:ℝ) < 1 := (div_lt_one h.size).mpr (by linarith [h.rank_real])
  linarith

lemma unique (hp : projection e x = projection e y) : x = y := by
  apply h.coord_ext
  intro i
  have hb := congrFun hp i
  rw [projection,projection,h.value,h.value] at hb
  exact mul_left_cancel₀ h.pos.ne' hb

end Frame

lemma spacing (hx : integerOn (coroots e) x) : Integral (projection e x) := by
  intro i j
  obtain ⟨b,hb⟩ := hx _ (coroot e i j)
  rw [real_inner_comm,inner_sub_left] at hb
  exact ⟨b,hb⟩

lemma spike_cost (i : Fin n) : quadratic (spike i) = 2*((n:ℝ)-1) ∧
    linear (spike i) = 2*((n:ℝ)-1) := by
  have hs (u v) : spike i u - spike i v = marker {i} u - marker {i} v := by
    simp [spike,marker,eq_comm]
  have ht (u v) : |marker {i} u-marker {i} v| = (marker {i} u-marker {i} v)^2 := by
    unfold marker;split_ifs <;> norm_num
  have hh : quadratic (marker {i}) = 2*((n:ℝ)-1) := by simp [binary]
  constructor
  · unfold quadratic
    simp_rw [hs]
    exact hh
  unfold linear
  simp_rw [hs,ht]
  exact hh


namespace Weights

variable (h : Weights r m e R)
include h

lemma formula (x : V) : r * energy R x =
    quadratic (projection e x)/(2*n) + m/4 * linear (projection e x) := by
  have hw (i j) : r * |⟪x,root r e i j⟫| =
      |projection e x i - projection e x j| := by
    rw [real_inner_comm,diff,projection,projection,h.value,h.value,← mul_sub,abs_mul,
      abs_of_pos h.pos]
  have ha := h.roots (fun a => |⟪x,a⟫|) (fun a => by simp) (by simp)
  rw [split_energy,linearCost,ha,h.scale,mul_div_cancel_left₀ _ (by have := h.size;positivity)]
  unfold linear
  simp_rw [← hw,← mul_sum]
  ring

lemma on_spike (i) : energy R (rescale r (e i)) = minimum n r m := by
  apply mul_left_cancel₀ h.pos.ne'
  rw [h.formula,h.vector,(spike_cost _).1,(spike_cost _).2,minimum,mul_div_cancel₀ _ h.pos.ne']
  ring

end Weights
end
end PolarHeat.TypeA
