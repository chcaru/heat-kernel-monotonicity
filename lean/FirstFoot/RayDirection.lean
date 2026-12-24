/-
Directional inequalities for each phase band of the infinite canonical product.
-/
import FirstFoot.RayAngles
import FirstFoot.RaySymbol

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {t : ℝ} {n : ℕ} {U : ℤ → ℝ}

theorem vector_eq (U : ℤ → ℝ) (c : ℝ) (hn : 0 < n) (z : ℂ) :
    let p := trunc U c n
    vector (window n) (stretch (-c) (diff p (ratio p))) z =
      series c (diff p (ratio p)) z := by
  intro p
  unfold series
  rw [tsum_eq_sum (s := window n)]
  · refine sum_congr rfl fun k _ => ?_
    rw [stretch,term,Complex.ofReal_mul,Complex.ofReal_exp,mul_comm _ (diff _ _ _:ℂ),
      mul_assoc,← Complex.exp_add]
    push_cast
    ring_nf
  intro k hk
  rw [term,show diff p (ratio p) k = 0 from outside U c hn k hk]
  simp

theorem coeff_root {p : IntegerLaw} (hz : 0 < p.mass 0) (ho : 0 < p.mass 1) (c : ℝ) :
    exp (root p c - c) = ratio p := by
  rw [root,add_sub_cancel_left,ratio,exp_log (div_pos hz ho)]

theorem expandable (ht : t ∈ Heights) (U : ℤ → ℝ) (c : ℝ) (hn : 0 < n) :
    Expandable t (winding U (root (trunc U c n) c) t n) := by
  let p := trunc U c n
  refine ⟨-(n:ℤ)-1,n,window n,stretch (-c) (diff p (ratio p)),by omega,by omega,
    fun i hi => ?_,fun i _ => aligned_diff (trunc_pf U c n) (trunc_one U c hn) c i,
    winding_cont ht _ _ _,winding_left ht _ _ _,winding_right ht _ _ _,?_⟩
  · simpa only [window,mem_erase,mem_Icc] using hi
  intro x
  have he := diff_polar (exchange_trunc U x c n) ht (trunc_faces ht U x n) (root p c)
  rw [coeff_root (trunc_zero U c n) (trunc_one U c hn)] at he
  rw [vector_eq U c hn]
  exact he

theorem Tails.approx (h : Tails U) (ht : t ∈ Heights) (c : ℝ) :
    Approximated t (fun x => lift U (root (h.law c) c) x t) :=
  ⟨fun n => winding U (root (trunc U c n) c) t n,
    (eventually_gt_atTop 0).mono (fun _ hn => expandable ht U c hn),
    h.winding_limit ht c⟩

theorem Tails.directed (h : Tails U) (ht : t ∈ Heights) (c : ℝ) (j : ℤ) :
    Contour.Directed (fun x => lift U (root (h.law c) c) x t - edge j) t :=
  (h.approx ht c).directed j

end RayCount

end
end HeatKernel.FirstFoot
