/-
Two adjacent images give a uniform modulus for the full periodic force.
-/
import FirstFoot.CoolStiff

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {T x y : ℝ}

def pair (T z : ℝ) := force z - force (2*T-z)

theorem pair_d (hx : 0 < x) (ht : x < 2*T) :
    HasDerivAt (pair T) (-(stiffness x + stiffness (2*T-x))) x := by
  have h := (force_deriv (sub_pos.mpr ht)).comp x ((hasDerivAt_id' x).const_sub (2*T))
  refine ((force_deriv hx).fun_sub h).congr_deriv ?_
  ring

theorem pair_difference (hx : 0 < x) (hy : y < 2*T) (he : x ≤ y) :
    2*stiffness T*(y-x) ≤ pair T x - pair T y := by
  rcases he.eq_or_lt with rfl|h
  · simp
  have hd (u : ℝ) (hu : u ∈ Set.Icc x y) :=
    pair_d (hx.trans_le hu.1) (hu.2.trans_lt hy)
  obtain ⟨c,hc,hdc⟩ := exists_hasDerivAt_eq_slope (pair T)
    (fun u => -(stiffness u + stiffness (2*T-u))) h
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Set.Ioo_subset_Icc_self hu))
  have hl := paired (hx.trans hc.1) (sub_pos.mpr (hc.2.trans hy)) (by ring : c+(2*T-c) = 2*T)
  have hr := sub_pos.mpr h
  linarith only [(eq_div_iff hr.ne').mp hdc,mul_le_mul_of_nonneg_right hl hr.le]

def images (T x : ℝ) (k : ℤ) := force (x+k*(2*T))

theorem ordered_images (hx : 0 < x) (hy : y < 2*T) (he : x ≤ y) (k : ℤ) :
    images T y k ≤ images T x k := by
  have ht : 0 < 2*T := hx.trans_le (he.trans hy.le)
  unfold images
  rcases le_or_gt 0 k with hk|hk
  · have h : 0 ≤ (k:ℝ)*(2*T) := mul_nonneg (by exact_mod_cast hk) ht.le
    apply force_anti <;> first | linarith | (rw [Set.mem_Ioi]; linarith)
  have hl : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have hm := mul_le_mul_of_nonneg_right hl ht.le
  rw [show force (y+k*(2*T)) = -force (-(y+k*(2*T))) by rw [force_neg,neg_neg],
    show force (x+k*(2*T)) = -force (-(x+k*(2*T))) by rw [force_neg,neg_neg]]
  apply neg_le_neg
  apply force_anti <;> first | linarith | (rw [Set.mem_Ioi]; linarith)

theorem wrapped_difference (hx : 0 < x) (hy : y < 2*T) (he : x ≤ y)
    (ha : Summable (images T x)) (hb : Summable (images T y)) :
    2*stiffness T*(y-x) ≤ wrapped T force x - wrapped T force y := by
  have hu := (ha.sub hb).sum_le_tsum ({0,-1} : Finset ℤ) fun k _ =>
    sub_nonneg.mpr (ordered_images hx hy he k)
  have hd := (ha.hasSum.sub hb.hasSum).tsum_eq
  rw [hd] at hu
  norm_num [images] at hu
  rw [show x+-(2*T) = -(2*T-x) by ring,show y+-(2*T) = -(2*T-y) by ring,
    force_neg,force_neg] at hu
  apply (pair_difference hx hy he).trans
  unfold pair wrapped
  linarith only [hu]

end Cooling

end
end HeatKernel.FirstFoot
