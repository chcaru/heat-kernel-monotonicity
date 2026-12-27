/-
Full support for every positive coefficient, all interior turns and every m ≥ 1.
-/
import FirstFoot.FreeGaussian
import FirstFoot.IndexedLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {y t c : ℝ} {Y : Jets.Path m} {X : Jets.Path (m+1)} {Z : Jets.Path (m+2)}

theorem free_cdf (p : ℕ) (ht : 0 < t)
    (hX : Product X m 1 m y) (hY : Mixed.Common Y) (hZ : Product Z m 2 (m+1) y) :
    ∃ q : IntegerLaw, q.Full ∧
      ∀ i, HasDerivAt (tailFrom m p ht y (Y.X t i)) (-q.cdf i) 0 := by
  let f := slide p (X.X t)
  let c := (f 0+f 1)/2
  have hi : Inside f c := by
    have h : f 0 < f 1 := ((X.row t ht).slide p).strict (by decide)
    unfold c
    exact ⟨by linarith only [h],by linarith only [h]⟩
  let w := window X Y Z p ht hi
  obtain ⟨hn,hp⟩ := hX.moved ht c p
  obtain ⟨A,ha,he⟩ := make_indexed (P := w.P) m (m+1) p ht c y hn hp
  obtain ⟨b,hb,hw⟩ := free_minor p ht hi hY hZ A ha
  obtain ⟨q,hq,_,hd⟩ := w.law A hb hw
  refine ⟨q.shift p,hq.shift p,fun i => ?_⟩
  rw [q.cdf_shift]
  have hu : A.tau (w.Y (i-p)-w.c) = tailFrom m p ht y (Y.X t i) := by
    funext u
    change stein (atRadius (Y.X t (i-p+p)-c) (A.values u)) = _
    rw [sub_add_cancel,he,moved_weights]
    rfl
  rw [← hu]
  exact hd _

theorem free_law (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    ∃ q : IntegerLaw, LawFrom m p ht y q ∧ (∀ r, LawFrom m p ht y r → r = q) ∧ q.Full := by
  obtain ⟨Y,hY⟩ := Mixed.common_exists hm
  obtain ⟨X,hX⟩ := Mixed.product_exists hm hy hu
  obtain ⟨Z,hZ⟩ := Edge.last_product hm hy hu
  obtain ⟨q,hq,he⟩ := free_cdf p ht hX hY hZ
  have h : LawFrom m p ht y q := ⟨Y.X t,hY.spec ht hm,he⟩
  exact ⟨q,h,fun _ k => k.unique (lower_exists_unique hm ht) h,hq⟩

end Gaussian

end
end HeatKernel.FirstFoot
