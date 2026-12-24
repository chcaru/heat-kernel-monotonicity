/-
Linear operations and constant terms for absolutely summable Laurent series.
-/
import FirstFoot.RestrictedSum

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def D (f : ℤ → ℝ) (j : ℤ) := (j:ℝ)*f j

def rev (f : ℤ → ℝ) (j : ℤ) := f (-j)

def ct (f g : ℤ → ℝ) := conv f g 0

variable {f g k : ℤ → ℝ}

theorem sum_rev (hf : Summable f) : Summable (rev f) :=
  (Equiv.neg ℤ).summable_iff.mpr hf

theorem rev_conv (f g : ℤ → ℝ) : conv (rev f) (rev g) = rev (conv f g) := by
  funext j
  rw [rev,conv,conv,← (Equiv.neg ℤ).tsum_eq (fun i => f i*g (-j-i))]
  refine tsum_congr fun i => ?_
  simp [rev,sub_eq_add_neg,add_comm]

theorem rev_D (f : ℤ → ℝ) : D (rev f) = -rev (D f) := by
  funext j
  simp [rev,D]

theorem smul_conv (x : ℝ) (f g : ℤ → ℝ) :
    conv (x • f) g = x • conv f g := by
  funext j
  simp only [conv, Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]

theorem conv_smul (x : ℝ) (f g : ℤ → ℝ) :
    conv f (x • g) = x • conv f g := by
  rw [conv_comm,smul_conv,conv_comm g]

theorem neg_conv (f g : ℤ → ℝ) : conv (-f) g = -conv f g := by
  simpa using smul_conv (-1) f g

theorem conv_neg (f g : ℤ → ℝ) : conv f (-g) = -conv f g := by
  rw [conv_comm,neg_conv,conv_comm g]

theorem conv_add (hf : Summable f) (hg : Summable g) (hk : Summable k) :
    conv f (g+k) = conv f g+conv f k := by
  funext j
  refine (conv_sum hf (hg.add hk) j).unique
    (((conv_sum hf hg j).add (conv_sum hf hk j)).congr_fun fun i => ?_)
  simp only [mul_add]

theorem ct_sum (hf : Summable f) (hg : Summable g) :
    HasSum (fun i => f i*g (-i)) (ct f g) := by
  simpa only [ct,zero_sub] using conv_sum hf hg 0

theorem ct_swap (f g : ℤ → ℝ) : ct f g = ct g f := by
  rw [ct,ct,conv_comm]

theorem ct_assoc (hf : Summable f) (hg : Summable g) (hk : Summable k) :
    ct (conv f g) k = ct f (conv g k) :=
  congrFun (conv_assoc hf hg hk) 0

theorem ct_part (f g : ℤ → ℝ) : ct f (D g) = -ct (D f) g := by
  rw [ct,ct,conv,conv,← tsum_neg]
  exact tsum_congr fun i => by simp [D]; ring

theorem ct_point (f : ℤ → ℝ) : ct f point.mass = f 0 := by
  rw [ct_swap,ct,conv,tsum_eq_single (0:ℤ)]
  · simp [point]
  intro i hi
  simp [point,hi]

theorem ct_restricted (p q : IntegerLaw) : ct (D p.mass) q.mass = p.restricted q :=
  (p.restricted_conv q).symm

theorem ct_hit (p q : IntegerLaw) : ct p.mass q.mass = p.hit q := rfl
end Laurent

end
end HeatKernel.FirstFoot
