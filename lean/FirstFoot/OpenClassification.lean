/-
Both signs at all inner projections, stated directly for the raw normalized determinant.
-/
import FirstFoot.OpenSign

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open ThetaRows SignType

variable {m j : ℕ} {D T : ℝ} {A : ℝ → ℤ → ℝ}

theorem all_turn_cdf (hm : 0 < m) (hj : 0 < j) (ht : 0 < T)
    (hD : D ∈ Set.Ioo (0:ℝ) 1) (ha : Edge.Represents m T A) :
    Edge.IndexedLaw m j T D A (windingLaw hm hj ht hD) ∧
    (∀ q, Edge.IndexedLaw m j T D A q → q = windingLaw hm hj ht hD) ∧
    (windingLaw hm hj ht hD).Full := by
  have he := windingLaw_spec hm hj ht hD
  exact ⟨(Edge.indexed_iff hj hm ht hD ha).mpr he.1,
    fun _ h => he.2.1 _ ((Edge.indexed_iff hj hm ht hD ha).mp h),he.2.2⟩

theorem projection_classification (hj : 0 < j) (hm : j < m) (ht : 0 < T) :
    let q := projectionLaw hj hm ht
    let S := fun t => deriv (fun y => log (Mixed.indexedProfile m j t y)) ((j:ℝ)/m)
    let σ := sign (2*(j:ℝ)-m)
    q.Full ∧ HasDerivAt S (2*(q.mean-j)) T ∧
      sign (q.mean-j) = σ ∧ sign (S T) = σ ∧ sign (deriv S T) = σ := by
  have he := projection_response hj hm ht
  refine ⟨(projectionLaw_spec hj hm ht).2.2,he,projection_mean_sign hj hm ht,?_,?_⟩
  · dsimp only
    rw [(projection_uncorrected hj hm ht).deriv]
    exact projection_slope_sign hj hm ht
  rw [he.deriv,sign_mul,sign_pos (by norm_num : (0:ℝ)<2),one_mul]
  exact projection_mean_sign hj hm ht

end
end HeatKernel.FirstFoot
