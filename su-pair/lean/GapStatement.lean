/-
Standalone statement for ordered rows of the circle heat zeros.
The differential equation is written out at every integer label.
-/
import FirstFoot.GapProbability

open HeatKernel.FirstFoot Real Filter Finset
open scoped Topology

namespace GapStatement

/-- The force at the diagonal is zero by the real division convention
in Lean. The limit function is not required to be strictly increasing. -/
theorem rates {n : ℕ} (hn : 0 < n) (X v F : ℝ → ℤ → ℝ)
    (hc : ∀ i, ContinuousOn (fun t => X t i) (Set.Ici 0))
    (hz : ∀ i, X 0 i = 0)
    (ho : ∀ t, 0 < t → StrictMono (X t))
    (hp : ∀ t, 0 < t → ∀ i, X t (i+n) = X t i+2*t)
    (hv : ∀ i t, 0 < t → HasDerivAt (fun u => X u i) (v t i) t)
    (ha : ∀ i t, 0 < t → HasDerivAt (fun u => v u i) (F t i) t)
    (hf : ∀ t, 0 < t → ∀ i, HasSum (fun j =>
      cosh ((X t j-X t i)/2)/sinh ((X t j-X t i)/2)^3) (F t i))
    (hl : ∀ i, ∃ a, Tendsto (fun t => X t i/t) atTop (𝓝 a)) :
    (∀ i j, i < j → StrictMonoOn (fun t => X t j-X t i) (Set.Ici 0)) ∧
    ∀ T, 0 < T → StrictMono (v T) ∧
      (∀ i, 0 < (v T (i+1)-v T i)/2) ∧
      (∑ i ∈ range n, (v T (i+1)-v T i)/2) = 1 ∧
      (2 ≤ n → ∀ i, (v T (i+1)-v T i)/2 < 1) := by
  let m : Trajectory n :=
    ⟨X,v,F,fun t h => ⟨ho t h,hp t h⟩,hf,hc,hz,hv,ha⟩
  refine ⟨fun _ _ hij => m.distance_strict hn hl hij, ?_⟩
  intro T ht
  have h := m.gap_rate_prob hn hl ht
  exact ⟨m.velocity_strict hn hl ht,h.1,h.2,fun hn' => m.gap_rate_lt_one hn' hl ht⟩

#print axioms rates

end GapStatement
