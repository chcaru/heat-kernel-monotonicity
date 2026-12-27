/-
Localization of every zero of a normalized bilateral product.
-/
import FirstFoot.SampleBound

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

def turn : ℂ := 2*(π:ℂ)*Complex.I
def Rolls (F : ℂ → ℂ) : Prop := ∀ (z : ℂ) (k : ℤ), F (z+(k:ℂ)*turn) = F z

theorem rolls_series (c : ℝ) (f : ℤ → ℝ) : Rolls (series c f) := by
  intro z k
  refine tsum_congr fun i => ?_
  rw [term,term,show (i:ℂ)*(z+k*turn-c) = i*(z-c) + ((i*k:ℤ):ℂ)*turn by push_cast; ring,
    Complex.exp_add,turn,Complex.exp_int_mul_two_pi_mul_I,mul_one]

variable {U : ℤ → ℝ} {x : ℝ} (h : Tails U)

include h in
theorem separate (x : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, x ≠ U i → δ ≤ |x-U i| := by
  have he := (cloud_sum h x).summable.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (exp_pos (-1)))
  have hf := eventually_cofinite.mp he
  let f (i : ℤ) := if x = U i then 1 else |x-U i|
  obtain ⟨j,_,hj⟩ := (insert (0:ℤ) hf.toFinset).exists_min_image f (insert_nonempty _ _)
  have hp : 0 < f j := by
    unfold f
    split
    · exact one_pos
    next hn => exact abs_pos.mpr (sub_ne_zero.mpr hn)
  refine ⟨min 1 (f j),lt_min one_pos hp,fun i hi => ?_⟩
  by_cases hy : fall (x-U i) < exp (-1)
  · rw [fall,exp_lt_exp] at hy
    exact (min_le_left _ _).trans (by linarith only [hy])
  have hm : i ∈ hf.toFinset := hf.mem_toFinset.mpr hy
  refine (min_le_right _ _).trans ?_
  simpa only [f,if_neg hi] using hj i (mem_insert_of_mem hm)

theorem vanishes (c : ℝ) (i : ℤ) : canon h c (pt (U i) π) = 0 := by
  rw [canon_eval]
  suffices ∃ j, ‖fourier (pair U (U i) j).mass π‖ = 0 by
    obtain ⟨j,hj⟩ := this
    rw [Tails.law,(h.active (U i)).take_out j]
    apply mul_eq_zero_of_right
    apply norm_eq_zero.mp
    rw [plus_norm,hj,zero_mul]
  have he : bitNorm 0 π = 0 := by simp [single_center,cis,Complex.exp_pi_mul_I]
  revert i
  apply cases_label
  · intro j
    exact ⟨j,by rw [pair_norm,rightArg,sub_self,he,zero_mul]⟩
  intro j
  exact ⟨j,by rw [pair_norm,leftArg,sub_self,he,mul_zero]⟩

theorem no_other (hs : StrictMono U) (c : ℝ) {z : ℂ} (hz : canon h c z = 0) :
    ∃ i k : ℤ, z = pt (U i) π + (k:ℂ)*turn := by
  have hev : canon h c (pt z.re z.im) = 0 := by rw [show pt z.re z.im = z from Complex.re_add_im _,hz]
  rw [canon_eval] at hev
  have he := (mul_eq_zero.mp hev).resolve_left (Complex.ofReal_ne_zero.mpr (radial_pos h c z.re).ne')
  obtain ⟨δ,hd,hδ⟩ := separate h z.re
  obtain ⟨i,hi⟩ : ∃ i, z.re = U i := by
    by_contra! hh
    have hx := far h hd (fun i => hδ i (hh i)) z.im
    rw [he,norm_zero] at hx
    exact (exp_pos _).not_ge hx
  rw [hi] at he hδ
  have hx := near h hd i (fun j hj => hδ j (hs.injective.ne hj.symm)) z.im
  rw [he,norm_zero] at hx
  have hv : ‖1+cis z.im‖ = 0 := (norm_nonneg _).eq_or_lt.resolve_right
    (fun hp => hx.not_gt (mul_pos (half_pos hp) (exp_pos _))) |>.symm
  have hy : Complex.exp ((z.im:ℂ)*Complex.I) = Complex.exp ((π:ℂ)*Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp hv)
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hy
  refine ⟨i,k,?_⟩
  calc
    z = (z.re:ℂ)+(z.im:ℂ)*Complex.I := (Complex.re_add_im z).symm
    _ = _ := by rw [hk,hi,← add_assoc]; rfl

end Sampling

end
end HeatKernel.FirstFoot
