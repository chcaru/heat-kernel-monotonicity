/-
A single positive value on the ordinary ray determines the sign at every time.
-/
import FirstFoot.ZeroUnique

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m r σ : ℕ} {y : ℝ}

def Positive (f : Heat m) := ∃ t x, 0 < t ∧ 0 < f.eval t x

theorem positive_of_one {f : Heat m} (h : Positive f) (hn : ∀ t, 0 < t → ∀ x, f.eval t x ≠ 0)
    {t : ℝ} (ht : 0 < t) : 0 < f.eval t 0 := by
  obtain ⟨s,x,hs,hx⟩ := h
  have hc : ContinuousOn (fun u => f.eval u x) (Set.Ioi (0:ℝ)) := fun u hu =>
    (f.wr.chain (Set.mem_Ioi.mp hu) (hasDerivAt_const u x)).a.continuousAt.continuousWithinAt
  have he : 0 < f.eval t x := by
    by_contra! hh
    obtain ⟨u,hu,hz⟩ := isPreconnected_Ioi.intermediate_value
      (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr hs) hc (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hh,hx.le⟩)
    exact hn u hu x hz
  have hu : Continuous (f.eval t) :=
    continuous_iff_continuousAt.mpr fun z => (f.derivative ht z).continuousAt
  by_contra! hh
  obtain ⟨z,_,hz⟩ := isPreconnected_univ.intermediate_value
    (Set.mem_univ (0:ℝ)) (Set.mem_univ x) hu.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hh,he.le⟩)
  exact hn t ht z hz

theorem Good.ordinary (h : Good m r y) (hn : 0 < m+r) :
    ∀ t, 0 < t → ∀ x, (bank m (m+r+1) y r).eval t x ≠ 0 := by
  intro t ht
  obtain ⟨U,hu⟩ := at_time ht hn (h t ht)
  exact hu.ordinary

theorem Good.product (h : Good m r y) (hn : 0 < m+r)
    (hp : Positive (bank m (m+r+1) y r)) :
    ∃ P : Jets.Path (m+r), Product P m r (m+r+1) y := by
  obtain ⟨P,hP⟩ := h.row hn
  refine ⟨P,fun t ht => ?_⟩
  obtain ⟨b,_,hb⟩ := (hP t ht).product
  refine ⟨b,?_,hb⟩
  have hh := raw_real m r (m+r+1) ht y 0
  rw [hb,value_scale,mul_zero,neg_zero,exp_zero,one_mul] at hh
  change b*(canon (P.tail ht) 0 (0:ℝ)).re = _ at hh
  rw [canon_real,radial_self,Complex.ofReal_re,mul_one] at hh
  rw [hh]
  exact positive_of_one hp (h.ordinary hn) ht

theorem product_drop {P : Jets.Path (m+r)} (h : Product P m r (σ+2) y) :
    Product P m r σ y := by
  intro t ht
  simpa only [coefficient_period] using h t ht

end ThetaRows

end
end HeatKernel.FirstFoot
