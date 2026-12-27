/-
Identify the actual pinned derivative at a translated turn, including all normalizing terms.
-/
import FirstFoot.IndexedSite
import FirstFoot.IndexedScore
import FirstFoot.IndexedLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {Y : Jets.Path m} {y t : ℝ}

theorem Common.trace_from (p : ℕ) (h : Common Y) (ht : 0 < t) (hm : 0 < m) (hy : 0 < y) (hu : y < 1)
    (c : ℝ) (i : ℤ) :
    HasDerivAt (fun v => stein (weights m ht (y+p+v) (Y.X t i)))
      (-extract (exp (c-Y.X t i))
        (numerator (P m ht c (y+p)) (B m ht c (y+p)) (slopeAt Y t (y+p) i))) 0 := by
  have hn := translated_ne p hm ht hy hu c
  obtain ⟨F,hF⟩ := (A m ht c).deformation (y+p) hn (show _ = P m ht c (y+p) from rfl)
  have hb : F.B = B m ht c (y+p) := by
    funext j
    have hd := F.smooth j 0 F.here
    rw [hF] at hd
    exact hd.unique ((A m ht c).normal_deriv (y+p) j (by simpa only [add_zero] using hn))
  have hf : F.tau (Y.X t i-c) = fun v => stein (weights m ht (y+p+v) (Y.X t i)) := by
    funext v
    rw [Deformation.tau,Deformation.tilted,hF,A,actual_weights]
  rw [← hb,← hf,← neg_sub (Y.X t i) c]
  apply pinned
  have hev : ∀ᶠ v in 𝓝 (0:ℝ), y+v ∈ Set.Ioo (0:ℝ) 1 :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simpa using And.intro hy hu))
  filter_upwards [hev] with v hv
  rw [hF,show (A m ht c).normal (y+p) v = P m ht c (y+p+v) by simp only [P,Series.normal,add_zero],
    show slopeAt Y t (y+p) i - v = slopeAt Y t (y+p+v) i by unfold slopeAt; ring]
  rw [add_right_comm y (p:ℝ) v]
  exact h.site_from p ht hm hv.1 hv.2 c i

theorem Common.pin_from (h : Common Y) (p : ℕ) (ht : 0 < t) (hm : 0 < m) {L : IntegerLaw}
    (hy : 0 < y) (hu : y < 1) (hl : LawFrom m p ht y L) (c : ℝ) :
    pinning (Y.X t) (P m ht c (y+p)) (B m ht c (y+p)) (slopeAt Y t (y+p)) c L := by
  intro i
  have hd := hl.cdf (DualHeat.lower_exists_unique (by omega) ht) (h.spec ht (by omega)) i
  rw [← tau_turn] at hd
  exact neg_injective ((h.trace_from p ht (by omega) hy hu c i).unique hd)

end Mixed

end
end HeatKernel.FirstFoot
