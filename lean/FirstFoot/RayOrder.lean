/-
Normalized phase differences of interlacing products.
-/
import FirstFoot.RayRise

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {X U : ℤ → ℝ} {t s : ℝ}

theorem normalized_deriv (ht : t ∈ Heights) (w : ℝ) :
    HasDerivAt (fun y => atom t y / sin t) (Circle.k (cos t) w/2) w := by
  refine ((Atom.deriv ht w).div_const (sin t)).congr_deriv ?_
  have hp := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  field_simp

theorem normal_order (hs : s ∈ Heights) (ht : t ∈ Heights) (hst : s ≤ t)
    {x y : ℝ} (hxy : x ≤ y) :
    (atom s y - atom s x)/sin s ≤ (atom t y - atom t x)/sin t := by
  have hm : Monotone (fun w => atom t w/sin t - atom s w/sin s) := by
    refine monotone_of_hasDerivAt_nonneg
      (fun w => (normalized_deriv ht w).fun_sub (normalized_deriv hs w)) ?_
    intro w
    have hd := (Circle.valid_cos (Set.Ioo_subset_Ico_self ht)).denom w
    have hc := cos_le_cos_of_nonneg_of_le_pi hs.1.le ht.2.le hst
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (one_div_le_one_div_of_le hd (add_le_add_right hc _)) (by norm_num))
  have he := hm hxy
  rw [sub_div,sub_div]
  linarith only [he]

theorem interlace_cost {f g : ℝ → ℝ} (x : ℝ)
    (hf : ∀ t ∈ Heights, HasSum (angleTerm X x t) (f t))
    (hg : ∀ t ∈ Heights, HasSum (angleTerm U x t) (g t))
    (h : ∀ i, X i < U i) : Cost (fun t => f t - g t) := by
  have he (t : ℝ) (ht : t ∈ Heights) :
      HasSum (fun i => atom t (x-X i) - atom t (x-U i)) (f t-g t) :=
    ((hf t ht).sub (hg t ht)).congr_fun fun i => by simp [angleTerm]
  constructor
  · intro t ht
    rw [← (he t ht).tsum_eq]
    have hp (i : ℤ) : 0 < atom t (x-X i) - atom t (x-U i) :=
      sub_pos.mpr (Atom.strict ht (sub_lt_sub_left (h i) x))
    exact (he t ht).summable.tsum_pos (fun i => (hp i).le) 0 (hp 0)
  intro s hs t ht hst
  refine hasSum_le ?_ ((he s hs).div_const (sin s)) ((he t ht).div_const (sin t))
  exact fun i => normal_order hs ht hst (sub_le_sub_left (h i).le x)

theorem Gaps.left_cost (h : Gaps X U) (hX : Tails X) (hU : Tails U) (x : ℝ) :
    Cost (fun t => phase X x t + t - phase U x t) :=
  interlace_cost x (fun _ ht => hX.previous_sum x ht) (fun _ ht => hU.terms x ht)
    (fun i => (h i).1)

theorem Gaps.right_cost (h : Gaps X U) (hX : Tails X) (hU : Tails U) (x : ℝ) :
    Cost (fun t => phase U x t - phase X x t) :=
  interlace_cost x (fun _ ht => hU.terms x ht) (fun _ ht => hX.terms x ht)
    (fun i => (h i).2)

/-- Allow equality in the contribution of the reference array. -/
structure WeakCost (f : ℝ → ℝ) : Prop where
  pos : ∀ t ∈ Heights, 0 ≤ f t
  order : MonotoneOn (fun t => f t / sin t) Heights

theorem combine {f g v : ℝ → ℝ} (hf : Cost f) (hg : WeakCost g)
    (he : ∀ t ∈ Heights, v t = f t + g t) : Cost v := by
  constructor
  · intro t ht
    rw [he t ht]
    exact add_pos_of_pos_of_nonneg (hf.positive t ht) (hg.pos t ht)
  intro s hs t ht hst
  change v s / sin s ≤ v t / sin t
  rw [he s hs,he t ht,add_div,add_div]
  exact add_le_add (hf.order hs ht hst) (hg.order hs ht hst)

end RayCount

end
end HeatKernel.FirstFoot
