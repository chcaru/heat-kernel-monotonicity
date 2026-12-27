/-
Identifying coefficient tests with the physical displacement derivative at every lower label.
-/
import FirstFoot.MixedPinned

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {Y : Jets.Path m} {y t : ℝ}

theorem f_ne (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (c : ℝ) :
    (A m ht c).f y 0 ≠ 0 := by
  rw [A,at_one]
  exact neg_ne_zero.mpr (Edge.coeff_pos hm ht hy hu 1).ne'

theorem Common.trace (h : Common Y) (ht : 0 < t) (hm : 0 < m) (hy : 0 < y) (hu : y < 1)
    (c : ℝ) (i : ℤ) :
    HasDerivAt (fun v => stein (weights m ht (y+v) (Y.X t i)))
      (-extract (exp (c-Y.X t i))
        (numerator (P m ht c y) (B m ht c y) (slopeAt Y t y i))) 0 := by
  have hn := f_ne hm ht hy hu c
  obtain ⟨F,hF⟩ := (A m ht c).deformation y hn (show _ = P m ht c y from rfl)
  have hb : F.B = B m ht c y := by
    funext j
    have hd := F.smooth j 0 F.here
    rw [hF] at hd
    exact hd.unique ((A m ht c).normal_deriv y j (by simpa only [add_zero] using hn))
  have hf : F.tau (Y.X t i-c) = fun v => stein (weights m ht (y+v) (Y.X t i)) := by
    funext v
    rw [Deformation.tau,Deformation.tilted,hF,A,actual_weights]
  rw [← hb,← hf,← neg_sub (Y.X t i) c]
  apply pinned
  have hev : ∀ᶠ v in 𝓝 (0:ℝ), y+v ∈ Set.Ioo (0:ℝ) 1 :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simpa using And.intro hy hu))
  filter_upwards [hev] with v hv
  rw [hF,show (A m ht c).normal y v = P m ht c (y+v) by simp only [P,Series.normal,add_zero],
    show slopeAt Y t y i - v = slopeAt Y t (y+v) i by unfold slopeAt; ring]
  exact h.at_site ht hm hv.1 hv.2 c i

theorem foot_open (hm : 2 ≤ m) : 0 < foot (m+1) ∧ foot (m+1) < 1 := by
  simp only [foot,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have hp : 1 < (m:ℝ) := by exact_mod_cast hm
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr hp⟩

theorem Common.pin_at (h : Common Y) (ht : 0 < t) (hm : 2 ≤ m) {L : IntegerLaw}
    (hy : 0 < y) (hu : y < 1) (hl : LawAt m ht y L) (c : ℝ) :
    pinning (Y.X t) (P m ht c y) (B m ht c y)
      (slopeAt Y t y) c L := by
  obtain ⟨Z,hz,hd⟩ := hl
  have hZ := (DualHeat.lower_exists_unique (by omega : 0 < m) ht).unique hz (h.spec ht (by omega))
  subst Z
  intro i
  exact neg_injective ((h.trace ht (by omega) hy hu c i).unique (hd i))

theorem Common.pin (h : Common Y) (ht : 0 < t) (hm : 2 ≤ m) {L : IntegerLaw}
    (hl : FirstLaw m ht L) (c : ℝ) :
    pinning (Y.X t) (P m ht c (foot (m+1))) (B m ht c (foot (m+1)))
      (slopeAt Y t (foot (m+1))) c L :=
  h.pin_at ht hm (foot_open hm).1 (foot_open hm).2 hl c

end Mixed

end
end HeatKernel.FirstFoot
