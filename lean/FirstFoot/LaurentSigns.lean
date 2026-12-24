/-
Alternating signs as a multiplicative character on the label group.
-/
import FirstFoot.LaurentMarked

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

theorem sign_cos (j : ℤ) : (-1:ℝ)^j.natAbs = cos (j*π) := by
  rw [← cos_nat_mul_pi]
  rcases le_total 0 j with hj|hj
  · rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,abs_of_nonneg hj]
  rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,abs_of_nonpos hj,Int.cast_neg,
    neg_mul,cos_neg]

theorem sign_add (i j : ℤ) : (-1:ℝ)^(i+j).natAbs = (-1:ℝ)^i.natAbs * (-1:ℝ)^j.natAbs := by
  rw [sign_cos,sign_cos,sign_cos,Int.cast_add,add_mul,cos_add,sin_int_mul_pi,zero_mul,sub_zero]

theorem twist_conv (f g : ℤ → ℝ) : twist (conv f g) = conv (twist f) (twist g) := by
  funext k
  rw [twist,conv,conv,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [twist,twist,show (-1:ℝ)^k.natAbs =
    (-1:ℝ)^i.natAbs*(-1:ℝ)^(k-i).natAbs by rw [← sign_add,add_sub_cancel]]
  ring

theorem twist_twice (f : ℤ → ℝ) : twist (twist f) = f := by
  funext k
  rw [twist,twist,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem sign_total (p : IntegerLaw) : HasSum (twist p.mass) (p.evenPart π) := by
  exact (p.cosine π).congr_fun fun i => by rw [twist,sign_cos,mul_comm]

theorem D_twist (f : ℤ → ℝ) : D (twist f) = twist (D f) := by
  funext k
  unfold D twist
  ring

theorem D_scale (x : ℝ) (f : ℤ → ℝ) : D (x • f) = x • D f := by
  funext k
  simp only [D,Pi.smul_apply,smul_eq_mul]
  ring

theorem D_conv {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf' : Summable (D f)) (hg' : Summable (D g)) :
    D (conv f g) = conv (D f) g + conv f (D g) := by
  funext k
  refine ((conv_sum hf hg k).mul_left (k:ℝ)).unique ?_
  refine (((conv_sum hf' hg k).add (conv_sum hf hg' k))).congr_fun fun j => ?_
  rw [D,D,Int.cast_sub]
  ring

theorem conv_total {f g : ℤ → ℝ} {u v : ℝ} (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (conv f g) (u*v) :=
  sum_diagonal (sum_prod_real hf hg) (conv_sum hf.summable hg.summable)

theorem bern_pi {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    (bern ha.1).Faces π 0 := by
  have h : 0 < (bern ha.1).evenPart π := by
    rw [bern_cos,cos_pi,mul_neg_one,← sub_eq_add_neg]
    exact div_pos (sub_pos.mpr ha.2) (by linarith only [ha.1])
  exact ⟨_,h,by simp,by simp [bern_sin]⟩

theorem bits_pi {X : ℤ → ℝ} {n : ℕ} {T c : ℝ} (hr : OrderedLift n T X)
    (ht : 0 < T) (hi : Inside X c) : 0 < (hr.bits ht c).evenPart π := by
  unfold OrderedLift.bits
  refine Active.positive_transform _ (fun j => ?_)
  simpa using (bern_pi (hr.right_geo hi j)).plus (bern_pi (hr.left_geo hi j)).flip
theorem bits_zero_at {X : ℤ → ℝ} {n : ℕ} {T : ℝ} (hr : OrderedLift n T X)
    (ht : 0 < T) (i : ℤ) : (hr.bits ht (X i)).evenPart π = 0 := by
  rw [OrderedLift.bits,Active.remove (OrderedLift.active_bern (hr.right_sum ht (X i)))
    (OrderedLift.active_bern (hr.left_sum ht (X i))).flip i,even_plus]
  revert i
  apply cases_label
  · intro j
    rw [join_pos]
    simp [bern_cos,bern_sin,rightArg]
  intro j
  rw [join_neg]
  simp [even_flip,odd_flip,bern_cos,bern_sin,leftArg]

end Laurent

end
end HeatKernel.FirstFoot
