/-
In the right half, pair the positive and negative images before moving a source.
-/
import FirstFoot.PeriodicForce

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {T x y h k : ℝ}

def twin (T x h : ℝ) (i : ℕ) :=
  response x (h+i*(2*T))+response x (2*T-h+i*(2*T))

theorem twin_sum (hx : 0 ≤ x) (hh : x < h) (ht : h ≤ T) :
    HasSum (twin T x h) (duo T x h) := by
  have h₀ : 0 < T := by linarith
  have ha : 0 < h-x := by linarith
  have hb : 0 < 2*T-(h-x) := by linarith
  have hc : 0 < h+x := by linarith
  have hd : 0 < 2*T-(h+x) := by linarith
  have hv := ((side_sum ha h₀).hasSum.sub (side_sum hb h₀).hasSum).sub
    ((side_sum hc h₀).hasSum.sub (side_sum hd h₀).hasSum)
  rw [← (parts ha (by linarith : h-x < 2*T)).tsum_eq,
      ← (parts hc (by linarith : h+x < 2*T)).tsum_eq] at hv
  refine hv.congr_fun (fun i => ?_)
  dsimp only [twin,response,side]
  rw [show h+i*(2*T)-x=h-x+i*(2*T) by ring,
      show h+i*(2*T)+x=h+x+i*(2*T) by ring,
      show 2*T-h+i*(2*T)-x=2*T-(h+x)+i*(2*T) by ring,
      show 2*T-h+i*(2*T)+x=2*T-(h-x)+i*(2*T) by ring]
  ring

theorem right_source (hx : 0 ≤ x) (hh : x < h) (hk : h ≤ k) (ht : k ≤ T) :
    duo T x k ≤ duo T x h := by
  rcases hk.eq_or_lt with rfl|hz
  · exact le_rfl
  apply hasSum_le _ (twin_sum hx (hh.trans hz) ht) (twin_sum hx hh (hz.le.trans ht))
  intro i
  have he : 0 ≤ i*(2*T) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hp : 0 ≤ T+i*(2*T) := by linarith
  have hi := response_pair hx le_rfl (sub_nonneg.mpr ht) (sub_lt_sub_left hz T)
    (x := T+i*(2*T)) (by rw [abs_of_nonneg hp]; linarith)
  unfold twin
  rw [show T+i*(2*T)-(T-k)=k+i*(2*T) by ring,
      show T+i*(2*T)+(T-k)=2*T-k+i*(2*T) by ring,
      show T+i*(2*T)-(T-h)=h+i*(2*T) by ring,
      show T+i*(2*T)+(T-h)=2*T-h+i*(2*T) by ring] at hi
  exact hi

end Interlace

end
end HeatKernel.FirstFoot
