/-
Two regular branches and a negligible second derivative on an arbitrary simple bisector.
-/
import PolarHeat.BisectorCosets
import PolarHeat.SheetExpansion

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
variable {K : ℝ → V → ℝ} {S : ℝ → ℝ}
    (h : ∀ y, Nearest L (mid z) y ↔ y = 0 ∨ y = z)
include h

lemma sheet (hq : Q ≤ L) (hn : z ∉ Q) (p : SheetExpansion Q R weight G)
    (hc : Nearest L (mid z) c) :
    OffCut R (scale weight (‖mid z‖ ^ 2 / 2)) (G c) c (mid z) := by
  have hs := one h hq hn hc
  have he : ‖mid z-c‖ = ‖mid z-0‖ := le_antisymm (hc.2 _ L.zero_mem)
    (((h 0).mpr (Or.inl rfl)).2 c hc.1)
  rw [sub_zero] at he
  rw [← he]
  exact p.regular _ _ hs.1 hs.2

theorem two [FiniteDimensional ℝ V] [DiscreteTopology Q] [Fintype τ] (hq : Q ≤ L) (hn : z ∉ Q) (p : SheetExpansion Q R weight G)
    (tr : Transversal L Q W) :
    TwoSheets R (scale weight (‖mid z‖ ^ 2 / 2)) (totalKernel G W) z := by
  classical
  obtain ⟨i,hi⟩ := tr.complete _ L.zero_mem
  obtain ⟨j,hj⟩ := tr.complete _ ((h z).mpr (Or.inr rfl)).1
  have hne : j ≠ i := by
    rintro rfl
    exact hn (by simpa using Q.sub_mem hj hi)
  let s := (univ.erase i).erase j
  refine ⟨⟨G 0,G z,fun t y => ∑ k ∈ s, G (W k) t y,
    sheet h hq hn p ((h _).mpr (Or.inl rfl)),
    sheet h hq hn p ((h _).mpr (Or.inr rfl)),
    fun t ht => ContDiff.sum fun k _ => p.smooth _ t ht,?_,?_⟩⟩
  · intro t _
    funext y
    simp only [totalKernel,p.congr _ _ hi,p.congr _ _ hj,s]
    rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hne,mem_univ j⟩),add_assoc]
  intro v
  apply p.negligible
  intro k hk
  obtain ⟨hkj,hk⟩ := mem_erase.mp hk
  exact gap h tr hi hj (mem_erase.mp hk).1 hkj

end Bisector
end
end PolarHeat
