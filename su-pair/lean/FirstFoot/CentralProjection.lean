/-
The logarithmic derivatives of the group density, both on open
edges and at all perpendicular projections. All derivatives in t
use physical time.
-/
import FirstFoot.CentralEdge

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Central
noncomputable section

open ThetaRows Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {m : ℕ} {j : ℤ} {D T t : ℝ}

open SignedChange SignType

def slope (m : ℕ) (j : ℤ) (D t : ℝ) :=
  deriv (fun y => log (Weyl.density t (edge m j y))) D

theorem spatial (hm : 0 < m) (j : ℤ) (ht : 0 < t) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => log (Weyl.density t (edge m j y))) (slope m j D t) D ∧
    slope m j D t = deriv (fun y => log (rawZ m j (π^2/t) y)) D := by
  have h := rawZ_slope hm hD (PhysicalTime.inverse_pos ht) j
  have hg := h.const_add (log (multiplier m t))
  have he : (fun y => log (Weyl.density t (edge m j y))) =ᶠ[𝓝 D]
      (fun y => log (multiplier m t) + log (rawZ m j (π^2/t) y)) := by
    filter_upwards [Ioo_mem_nhds hD.1 hD.2] with y hy
    rw [density_edge m j ht hy,log_mul (multiplier_pos m ht).ne'
      (rawZ_pos hm hy (PhysicalTime.inverse_pos ht) j).ne']
  have hd := hg.congr_of_eventuallyEq he
  rw [slope,hd.deriv,h.deriv]
  exact ⟨hd,rfl⟩

theorem mixed (hm : 0 < m) (j : ℤ) (ht : 0 < t) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    let q := Edge.windingZ hm (PhysicalTime.inverse_pos ht) hD j
    HasDerivAt (slope m j D) (2*π^2/t^2 * (m*(j+D)/(m+1)-q.mean)) t := by
  intro q
  have hr := rawZ_mixed hm hD (PhysicalTime.inverse_pos ht) j
  have hi := ((hasDerivAt_const t (π^2)).fun_div (hasDerivAt_id' t) ht.ne')
  refine ((hr.comp t hi).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (spatial hm j hs hD).2
  · unfold q
    ring

theorem projection {k : ℕ} (hk : 0 < k) (hm : k < m) (ht : 0 < t) :
    let q := projectionLaw hk hm (PhysicalTime.inverse_pos ht)
    let S := slope m k ((k:ℝ)/m)
    HasDerivAt S (2*π^2/t^2*(k-q.mean)) t ∧
      sign (S t) = sign (2*(k:ℝ)-m) ∧ sign (deriv S t) = sign ((m:ℝ)-2*k) := by
  intro q S
  obtain ⟨hd,hs,hv⟩ := PhysicalTime.projection hk hm ht (C := multiplier m)
    (fun _ h => multiplier_pos m h)
  have he : S =ᶠ[𝓝 t] fun s => deriv
      (fun y => log (multiplier m s * Mixed.indexedProfile m k (π^2/s) y)) ((k:ℝ)/m) := by
    filter_upwards [lt_mem_nhds ht] with s hu
    rw [PhysicalTime.slope_eq hk hm hu (C := multiplier m) (multiplier_pos m hu)]
    have hh := (spatial (hk.trans hm) k hu (projection_inside hk hm)).2
    simpa only [S,SignedChange.rawZ,Int.cast_natCast,Mixed.indexedProfile] using hh
  rw [he.eq_of_nhds,he.deriv_eq]
  exact ⟨hd.congr_of_eventuallyEq he,hs,hv⟩

end
end HeatKernel.FirstFoot.Central
