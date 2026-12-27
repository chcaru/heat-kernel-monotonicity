/-
The principal lift gives the exact leading term off the cut locus.
The same comparison gives a one-sided rate on the cut locus.
-/
import CommonRay.Decay
import CommonRay.Newton
import MatrixHeat.TwoPoint

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open Radial (normSq minimal)
variable {u : Vec n} {a t : ℝ} {g : SU n}

theorem level_asymptotic (hu : minimal u) {s : ℝ} (hs : 0 ≤ s) (h1 : s < 1) :
    let w := s • u
    Tendsto (fun T => exp (normSq w*T) * level (orders w) T w 0) atTop (𝓝 (amplitude w)) := by
  let w := s • u
  have hl := (tail_level hu hs h1).add_const (amplitude w)
  rw [zero_add] at hl
  refine hl.congr fun T => ?_
  rw [principal_det (unique_inside hu hs h1) T,mul_sub,mul_left_comm _ (amplitude _),
    ← exp_add,neg_mul,mul_comm T (normSq _),add_neg_cancel,exp_zero,mul_one,sub_add_cancel]

/-- Exponential weight for a trial squared distance a. -/
def zoom (a t : ℝ) := exp (a / (4*t))

theorem zoom_pos (a t : ℝ) : 0 < zoom a t := exp_pos _

theorem short_identity (hn : 0 < n) (ht : 0 < t) (hu : Coordinates g.val u) :
    (√t)^(n^2-1) * density t g =
      leadingConstant n * (π^degree n * wrap (π^2/t) u) * exp (t*rhoSq n) := by
  have hs := (Turns.scale_pos (n := n) hn (show 0 < π^2/t by positivity)).ne'
  rw [density_eq hn ht,Turns.value_eq _ _ hu]
  have he := scale_product hn ht
  rw [neg_mul,exp_neg] at he
  have hz := exp_pos (t*rhoSq n)
  field_simp at he
  field_simp
  linear_combination -wrap (π^2/t) u * he

def leading (u : Vec n) (A : ℝ) := leadingConstant n * (π^degree n * (A / normal u))

theorem scaled_limit (hn : 0 < n) (hu : Coordinates g.val u) {c A : ℝ}
    (hl : Tendsto (fun T => exp (c*T) * level (orders u) T u 0) atTop (𝓝 A)) :
    Tendsto (fun t => zoom ((2*π)^2*c) t * ((√t)^(n^2-1) * density t g)) (𝓝[>] 0)
      (𝓝 (leading u A)) := by
  have ht : Tendsto (fun t => π^2/t) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  have hc : Continuous (fun t : ℝ => exp (t * rhoSq n)) := by fun_prop
  have hh := (((((hl.comp ht).div_const (normal u)).const_mul (π^degree n)).const_mul
    (leadingConstant n))).mul (hc.continuousAt.continuousWithinAt :
      Tendsto (fun t => exp (t * rhoSq n)) (𝓝[>] 0) _)
  simp only [mul_one,zero_mul,exp_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  rw [Function.comp_apply,short_identity hn hs' hu,zoom,
    show (2*π)^2*c/(4*s)=c*(π^2/s) by field_simp; ring,wrap]
  ring

theorem upper (hn : 0 < n) (hu : Coordinates g.val u) (hm : minimal u)
    (ha : a < cost (generator u)) :
    Tendsto (fun t => zoom a t * density t g) (𝓝[>] 0) (𝓝 0) := by
  rw [square_cost] at ha
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  let c := b / (2*π)^2
  have hc : c < normSq u := (div_lt_iff₀' (by positivity : 0 < (2*π)^2)).mpr hb'
  have he := upper_level hm hc 0
  simp only [pow_zero,one_mul] at he
  have hd : 0 < (b-a)/4 := by linarith
  have hl := (scaled_limit hn hu he).mul (damped_limit (n^2-1) hd)
  rw [mul_zero,show (2*π)^2*c=b by unfold c; field_simp] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hs := sqrt_pos_of_pos ht'
  rw [zoom,zoom,show a/(4*t)=b/(4*t)+ -((b-a)/4)/t by field_simp; ring,exp_add]
  field_simp

theorem interior_limit (hn : 0 < n) (hu : minimal u) {s : ℝ} (hs : 0 ≤ s) (h1 : s < 1)
    (hg : Coordinates g.val (s • u)) :
    let w := s • u
    Tendsto (fun t => zoom (cost (generator w)) t * ((√t)^(n^2-1) * density t g))
      (𝓝[>] 0) (𝓝 (leading w (amplitude w))) := by
  simp only [square_cost]
  exact scaled_limit hn hg (level_asymptotic hu hs h1)

theorem leading_ne (hn : 0 < n) (u : Vec n) : leading u (amplitude u) ≠ 0 :=
  mul_ne_zero (leading_pos hn).ne' (mul_ne_zero (pow_ne_zero _ pi_ne_zero)
    (div_ne_zero (amplitude_ne u) (normal_ne u)))

theorem local_lower (hn : 0 < n) (hu : minimal u) {s : ℝ} (hs : 0 ≤ s) (h1 : s < 1)
    (hg : Coordinates g.val (s • u)) (ha : cost (generator (s • u)) < a) :
    Tendsto (fun t => zoom a t * density t g) (𝓝[>] 0) atTop := by
  let d := cost (generator (s • u))
  have hl := interior_limit hn hu hs h1 hg
  have hp : 0 < leading (s • u) (amplitude (s • u)) := by
    refine lt_of_le_of_ne (ge_of_tendsto hl ?_) (Ne.symm (leading_ne hn _))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (zoom_pos _ _).le (mul_nonneg (pow_nonneg (sqrt_nonneg _) _)
      (density_nonneg hn ht _))
  have hd : 0 < (a-d)/4 := by unfold d; linarith
  have hz := damped_limit 0 hd
  simp only [pow_zero,inv_one,one_mul] at hz
  have ht : Tendsto (fun t : ℝ => (√t)^(n^2-1)) (𝓝[>] 0) (𝓝 ((√(0:ℝ))^(n^2-1))) :=
    ((continuous_sqrt.pow _).tendsto _).mono_left nhdsWithin_le_nhds
  apply tendsto_atTop.2
  intro M
  have hm := (ht.mul hz).const_mul M
  rw [mul_zero,mul_zero] at hm
  filter_upwards [self_mem_nhdsWithin,hm.eventually_lt hl hp] with t hpos h
  have ht' : 0 < t := hpos
  have hq := pow_pos (sqrt_pos_of_pos ht') (n^2-1)
  let w := (√t)^(n^2-1) * exp (-((a-d)/4)/t)
  have hw : 0 < w := mul_pos hq (exp_pos _)
  have he : zoom a t * density t g * w =
      zoom d t * ((√t)^(n^2-1) * density t g) := by
    dsimp [zoom,w]
    rw [show d/(4*t)=a/(4*t)+ -((a-d)/4)/t by field_simp; ring,exp_add]
    ring
  exact le_of_mul_le_mul_right (h.le.trans_eq he.symm) hw

end
end HeatKernel.FirstFoot.CommonRay
