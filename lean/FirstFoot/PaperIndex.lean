/-
The printed tail defines the same law for any nonzero scalar normalization, even a turn-dependent one.
-/
import FirstFoot.PaperTail
import FirstFoot.IndexedSegment
import FirstFoot.EdgeLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m j : ℕ} {t r D : ℝ} {A : ℝ → Coeff} {q : IntegerLaw}

theorem tailAt_scale (j : ℕ) (a : Coeff) (x : ℝ) (hr : r ≠ 0) :
    tailAt j (r • a) x = tailAt j a x := by
  unfold tailAt
  exact tsum_congr fun k => by
    simp only [h_scale a x hr,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hr]

theorem tailAt_derivative (s : ℕ) {A : ℝ → Coeff} (hm : 0 < m) (ht : 0 < t)
    {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (ha : Represents m t A) (x v : ℝ) :
    HasDerivAt (fun y => tailAt (s+1) (A y) x) v p ↔ HasDerivAt (Gaussian.tailFrom m s ht p x) v 0 := by
  have he (u : ℝ) (hu : p+u ∈ Set.Ioo (0:ℝ) 1) :
      tailAt (s+1) (A (p+u)) x = Gaussian.tailFrom m s ht p x u := by
    obtain ⟨b,hb,hh⟩ := ha _ hu.1 hu.2
    rw [hh,tailAt_scale _ _ _ hb]
    exact tailAt_eq s (by omega) ht hu.1 hu.2 x
  constructor
  · intro h
    have hi : HasDerivAt (fun u => p+u) 1 0 := (hasDerivAt_id' _).const_add _
    have hd := (show HasDerivAt (fun y => tailAt (s+1) (A y) x) v (p+0) by simpa using h).comp 0 hi
    rw [mul_one] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [hi.continuousAt (isOpen_Ioo.mem_nhds (by simpa using hp))] with u hu
    exact (he u hu).symm
  intro h
  have hi : HasDerivAt (fun u => u-p) 1 p := (hasDerivAt_id' _).sub_const _
  have hd := (show HasDerivAt (Gaussian.tailFrom m s ht p x) v (p-p) by rwa [sub_self]).comp (h := fun u => u-p) p hi
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hp] with u hu
  simpa only [add_sub_cancel,Function.comp_apply] using he (u-p) (by rwa [add_sub_cancel])

def IndexedLaw (m j : ℕ) (t D : ℝ) (A : ℝ → Coeff) (q : IntegerLaw) :=
  ∃ Y, Lower m t Y ∧ ∀ i, HasDerivAt (fun y => tailAt j (A y) (Y i)) (-q.cdf i) D

theorem indexed_iff (hj : 0 < j) (hm : 0 < m) (ht : 0 < t) (hD : 0 < D ∧ D < 1)
    (ha : Represents m t A) :
    IndexedLaw m j t D A q ↔ LawFrom m (j-1) ht D q := by
  cases j with
  | zero => omega
  | succ p =>
    simp only [IndexedLaw,LawFrom,Nat.succ_sub_one,tailAt_derivative p hm ht hD ha]

theorem IndexedLaw.cdf (h : IndexedLaw m j t D A q) (hm : 0 < m) (ht : 0 < t)
    {Y : ℤ → ℝ} (hy : Lower m t Y) (i : ℤ) :
    HasDerivAt (fun y => tailAt j (A y) (Y i)) (-q.cdf i) D := by
  obtain ⟨Z,hz,he⟩ := h
  rw [(lower_exists_unique hm ht).unique hy hz]
  exact he i

end Edge

end
end HeatKernel.FirstFoot
