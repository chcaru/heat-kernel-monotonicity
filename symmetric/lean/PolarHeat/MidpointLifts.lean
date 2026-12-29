/-
The midpoint normal equation from ordinary off-cut inputs on the individual lifts.
-/
import PolarHeat.SheetExpansion
import PolarHeat.PairGenerators

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {σ : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

variable [FiniteDimensional ℝ V] [DiscreteTopology Q] [Fintype τ]

omit [FiniteDimensional ℝ V] [DiscreteTopology Q] [Fintype τ] in
lemma Outside.sheet (h : Outside L H z) (hq : Q ≤ H) (p : SheetExpansion Q R σ G)
    (hc : Nearest L (mid z) c) :
    OffCut R (scale σ (‖mid z‖ ^ 2 / 2)) (G c) c (mid z) := by
  have hs := h.unique_sheet hq hc
  have he : ‖mid z-c‖ = ‖mid z-0‖ := le_antisymm (hc.2 _ L.zero_mem)
    (((h.midpoint 0).mpr (Or.inl rfl)).2 c hc.1)
  rw [sub_zero] at he
  rw [← he]
  exact p.regular _ _ hs.1 hs.2

theorem Outside.two (h : Outside L H z) (hq : Q ≤ H) (p : SheetExpansion Q R σ G)
    (tr : Transversal L Q W) :
    TwoSheets R (scale σ (‖mid z‖ ^ 2 / 2)) (totalKernel G W) z := by
  classical
  obtain ⟨i,hi⟩ := tr.complete _ L.zero_mem
  obtain ⟨j,hj⟩ := tr.complete _ h.mem
  have hn : j ≠ i := by
    rintro rfl
    exact h.away (hq (by simpa using Q.sub_mem hj hi))
  let s := (univ.erase i).erase j
  refine ⟨⟨G 0,G z,fun t y => ∑ k ∈ s, G (W k) t y,
    h.sheet hq p ((h.midpoint _).mpr (Or.inl rfl)),
    h.sheet hq p ((h.midpoint _).mpr (Or.inr rfl)),
    fun t ht => ContDiff.sum fun k _ => p.smooth _ t ht,?_,?_⟩⟩
  · intro t _
    funext y
    simp only [totalKernel,p.congr _ _ hi,p.congr _ _ hj,s]
    rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hn,mem_univ j⟩),add_assoc]
  intro v
  apply p.negligible
  intro k hk
  obtain ⟨hkj,hk⟩ := mem_erase.mp hk
  exact tr.far_mid h hi hj (mem_erase.mp hk).1 hkj

theorem Outside.normal [DiscreteTopology L] (h : Outside L H z) (hq : Q ≤ H)
    (p : SheetExpansion Q R σ G) (tr : Transversal L Q W)
    (hr : CentralValues R z) (hk : TwiceRegular L (totalKernel G W))
    (hi : (good L (totalKernel G W)).Infinite) : Deck.Normal R z :=
  fun _ hv => by_contra fun he => hi (h.midpoint_obstruction hk (h.two hq p tr) hr hv he)
end
end PolarHeat
