/-
When the finite test succeeds, either every reflected arc ties or every proper comparison is strict.
-/
import FirstFoot.GapLimits

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

open ArcRank
variable {n : ℕ} (m : Trajectory n) {A : ℤ → ℝ} {a : ℤ} {T : ℝ}
    (hu : ∀ i, Tendsto (fun t => m.X t i/t) atTop (𝓝 (A i)))
include hu

theorem strict_of_test (hn : 0 < n) (h : test n A a) (hs : ¬ ArcRank.symmetry A a)
    (ht : 0 < T) : StrictAntiOn (pairCenter (m.X T) a) ↑(representatives n a) := by
  have ho := test_iff.mp h
  have hi : (a+1)/2 ∈ representatives n a := mem_reps.mpr (by omega)
  have hj : (a+n)/2 ∈ representatives n a := mem_reps.mpr (by omega)
  have hu' := fun i (_ : i ∈ representatives n a) => m.center_limits hu a i
  rcases (ho hi hj (by omega)).lt_or_eq with hp|he
  · exact m.strict_profile hn hu' ho hp ht
  apply False.elim (hs ((m.symmetry_iff_all hu hn).mpr ?_))
  intro t h₀
  have hc := m.equal_profile hn hu' ho he h₀
  exact symmetry_iff.mpr fun i j => (hc i).trans (hc j).symm

theorem arc_dichotomy (hn : 0 < n) (h : test n A a) (ht : 0 < T)
    {i j l : ℤ} (hij : i < j) (hji : j < i+n) (hl : 0 < l) (hl' : l < n)
    (ha : i+j+l = a) :
    block (m.X T) l j ≤ block (m.X T) l i ∧
    (block (m.X T) l j = block (m.X T) l i ↔ ArcRank.symmetry A a) := by
  by_cases hs : ArcRank.symmetry A a
  · have he := (equal_blocks ((m.symmetry_iff_all hu hn).mp hs T ht) ha).symm
    exact ⟨he.le,iff_of_true he hs⟩
  have he := ArcRank.compare (m.row T ht) (m.strict_of_test hu hn h hs ht)
    ha hij hji hl hl'
  exact ⟨he.le,iff_of_false he.ne hs⟩

end Trajectory

end
end HeatKernel.FirstFoot
