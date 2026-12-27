/-
Scalar invariance and the dictionary between the derivative in D and displacement along the edge.
-/
import FirstFoot.EdgeIndex

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t r : ℝ}

theorem h_scale (a : Coeff) (x : ℝ) (hr : r ≠ 0) : h (r • a) x = h a x := by
  unfold h eval
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (exp _) r,mul_left_comm (↑(_:ℤ):ℝ) r,
    tsum_mul_left,mul_div_mul_left _ _ hr]

theorem tail_scale (a : Coeff) (x : ℝ) (hr : r ≠ 0) : tail (r • a) x = tail a x := by
  unfold tail
  exact tsum_congr fun k => by
    simp only [h_scale a x hr,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hr]

def Represents (m : ℕ) (t : ℝ) (A : ℝ → Coeff) :=
  ∀ y, 0 < y → y < 1 → ∃ b : ℝ, b ≠ 0 ∧ A y = b • coeff m t y

theorem represents_coeff (m : ℕ) (t : ℝ) : Represents m t (coeff m t) :=
  fun _ _ _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩

theorem foot_eq (m : ℕ) : foot (m+1) = 1/(m:ℝ) := by simp [foot]

theorem tail_derivative_at {A : ℝ → Coeff} (hm : 3 ≤ m) (ht : 0 < t)
    {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (ha : Represents m t A) (x v : ℝ) :
    HasDerivAt (fun y => tail (A y) x) v p ↔ HasDerivAt (Gaussian.tauAt m ht p x) v 0 := by
  have he (u : ℝ) (hu : p+u ∈ Set.Ioo (0:ℝ) 1) :
      tail (A (p+u)) x = Gaussian.tauAt m ht p x u := by
    obtain ⟨b,hb,hh⟩ := ha _ hu.1 hu.2
    rw [hh,tail_scale _ _ hb]
    exact tail_eq (by omega) ht hu.1 hu.2 x
  constructor
  · intro h
    have hi : HasDerivAt (fun u => p+u) 1 0 := (hasDerivAt_id' _).const_add _
    have hd := (show HasDerivAt (fun y => tail (A y) x) v (p+0) by simpa using h).comp 0 hi
    rw [mul_one] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [hi.continuousAt (isOpen_Ioo.mem_nhds (by simpa using hp))] with u hu
    exact (he u hu).symm
  intro h
  have hi : HasDerivAt (fun u => u-p) 1 p := (hasDerivAt_id' _).sub_const _
  have hd := (show HasDerivAt (Gaussian.tauAt m ht p x) v (p-p) by rwa [sub_self]).comp (h := fun u => u-p) p hi
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hp] with u hu
  simpa only [add_sub_cancel,Function.comp_apply] using he (u-p) (by rwa [add_sub_cancel])

theorem tail_derivative {A : ℝ → Coeff} (hm : 3 ≤ m) (ht : 0 < t)
    (ha : Represents m t A) (x v : ℝ) :
    HasDerivAt (fun y => tail (A y) x) v (1/(m:ℝ)) ↔ HasDerivAt (Gaussian.tau m ht x) v 0 := by
  rw [← foot_eq m]
  exact tail_derivative_at hm ht (Terminal.foot_range hm) ha x v

end Edge

end
end HeatKernel.FirstFoot
