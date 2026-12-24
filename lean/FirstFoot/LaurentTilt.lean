/-
Exponential change of tilt in an infinite product of integer laws.
-/
import FirstFoot.LaurentSigns

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def stretch (x : ℝ) (f : ℤ → ℝ) (k : ℤ) := exp (k*x)*f k

theorem stretch_conv (x : ℝ) (f g : ℤ → ℝ) :
    stretch x (conv f g) = conv (stretch x f) (stretch x g) := by
  funext k
  rw [stretch,conv,conv,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  unfold stretch
  rw [show exp (k*x) = exp (i*x)*exp (↑(k-i)*x) by
    rw [← exp_add,Int.cast_sub]
    congr 1
    ring]
  ring

theorem stretch_smul (a x : ℝ) (f : ℤ → ℝ) :
    stretch x (a • f) = a • stretch x f := by
  funext k
  simp only [stretch,Pi.smul_apply,smul_eq_mul]
  ring

theorem twist_stretch (x : ℝ) (f : ℤ → ℝ) :
    twist (stretch x f) = stretch x (twist f) := by
  funext k
  unfold twist stretch
  ring

def Change (x : ℝ) (p q : IntegerLaw) :=
  ∃ a : ℝ, 0 < a ∧ stretch x p.mass = a • q.mass

namespace Change

variable {x : ℝ} {p q r s : IntegerLaw}

theorem plus (h : Change x p q) (h' : Change x r s) :
    Change x (p.plus r) (q.plus s) := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := h'
  refine ⟨a*b,mul_pos ha hb,?_⟩
  change stretch x (conv p.mass r.mass) = (a*b) • conv q.mass s.mass
  rw [stretch_conv,hu,hv,smul_conv,conv_smul,smul_smul]

theorem flipped (h : Change (-x) p q) : Change x p.flip q.flip := by
  obtain ⟨a,ha,hu⟩ := h
  refine ⟨a,ha,?_⟩
  funext k
  simpa only [IntegerLaw.flip,stretch,Pi.smul_apply,smul_eq_mul,Int.cast_neg,
    neg_mul_neg] using congrFun hu (-k)

theorem at_point (x : ℝ) : Change x point point := by
  refine ⟨1,one_pos,?_⟩
  funext k
  by_cases he : k = 0 <;> simp [he,stretch,point]

theorem factor {a b : ℝ} (he : x+a = b) :
    Change x (bern (exp_pos a)) (bern (exp_pos b)) := by
  refine ⟨(1+exp b)/(1+exp a),by positivity,?_⟩
  funext k
  simp only [stretch,bern,bit,Pi.smul_apply,smul_eq_mul]
  split_ifs with hk hk
  · subst k
    simp
    field_simp
  · subst k
    rw [Int.cast_one,one_mul,← he,exp_add]
    field_simp
  ring

theorem ratio (h : Change x p q) (k : ℤ) :
    exp (k*x)*p.mass k * q.mass 0 = p.mass 0*q.mass k := by
  obtain ⟨a,_,hu⟩ := h
  have h0 := congrFun hu 0
  simp [stretch] at h0
  rw [← stretch,hu,h0,Pi.smul_apply,smul_eq_mul]
  ring

theorem limit {f g : ℕ → IntegerLaw} (hf : Active f) (hg : Active g)
    (he : ∀ j, Change x (f j) (g j)) : Change x hf.law hg.law := by
  have hm (n : ℕ) : Change x (partialLaw f n) (partialLaw g n) := by
    induction n with
    | zero => exact at_point _
    | succ n ih => exact ih.plus (he n)
  refine ⟨_,div_pos hf.mass_zero hg.mass_zero,?_⟩
  funext k
  have hu := ((hf.conv.entries k).const_mul (exp (k*x))).mul (hg.conv.entries 0)
  have hv := (hf.conv.entries 0).mul (hg.conv.entries k)
  have hr := tendsto_nhds_unique (hu.congr (fun i => (hm i).ratio k)) hv
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hg.mass_zero.ne']
  exact hr

end Change

theorem change_bits {X : ℤ → ℝ} {n : ℕ} {T : ℝ} (hr : OrderedLift n T X)
    (ht : 0 < T) (c x : ℝ) : Change x (hr.bits ht c) (hr.bits ht (c+x)) := by
  unfold OrderedLift.bits
  refine Change.limit _ _ (fun i => Change.plus ?_ (Change.flipped ?_))
  · exact Change.factor (show x+rightArg X c i = rightArg X (c+x) i by unfold rightArg; ring)
  exact Change.factor (show -x+leftArg X c i = leftArg X (c+x) i by unfold leftArg; ring)
end Laurent

end
end HeatKernel.FirstFoot
