/-
Isolate the active pair while retaining the finite mixed coefficient in the normalized sum.
-/
import PolarHeat.BisectorTail

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

variable {J : ℝ → V → ℝ}

variable [Fintype τ] [FiniteDimensional ℝ V] [DiscreteTopology Q]
    (h : ∀ y, Nearest L (mid z) y ↔ y = 0 ∨ y = z)
    (hn : z ∉ Q) (p : SheetExpansion Q R weight (shift J)) (tr : Transversal L Q W)
include h hn p tr

set_option maxHeartbeats 750000 in
theorem paired_sum (hd : Distant Q weight J) :
    ∃ U : ℝ → V → ℝ,
      (∀ t, 0 < t → ContDiff ℝ 2 (U t)) ∧
      (∀ t, 0 < t → totalKernel (shift J) W t =
        fun y => J t y + J t (y-z) + U t y) ∧
      Tendsto (fun t => scale weight (‖mid z‖^2/2) t * U t (mid z) / t)
        (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ v, Tendsto (fun t => scale weight (‖mid z‖^2/2) t * second (U t) (mid z) v z)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  obtain ⟨i,hi⟩ := tr.complete _ L.zero_mem
  obtain ⟨j,hj⟩ := tr.complete _ ((h z).mpr (Or.inr rfl)).1
  have hne : j ≠ i := by
    rintro rfl
    exact hn (by simpa using Q.sub_mem hj hi)
  let s := (univ.erase i).erase j
  have hh (k) (hk : k ∈ s) : ‖mid z‖^2/2 < cost Q (W k) (mid z) := by
    obtain ⟨hkj,hk⟩ := mem_erase.mp hk
    exact gap h tr hi hj (mem_erase.mp hk).1 hkj
  refine ⟨fun t y => ∑ k ∈ s, shift J (W k) t y,
    fun t ht => ContDiff.sum fun k _ => p.smooth _ _ ht,?_,
    (tail p s hd hh z z).1,fun v => (tail p s hd hh v z).2⟩
  intro t _
  funext y
  simp only [totalKernel,s]
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hne,mem_univ j⟩),add_assoc,
    ←p.congr _ _ hi,←p.congr _ _ hj]
  simp only [shift,sub_zero]

end Bisector
end
end PolarHeat
