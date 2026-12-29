/-
Regular sheets at a finite set of nearest representatives, with no hidden genericity assumptions.
-/
import PolarHeat.SheetExpansion
import PolarHeat.Contact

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

def Different (Q : Submodule ℤ V) (s : Finset V) : Prop :=
  ∀ c ∈ s, ∀ y ∈ s, y-c ∈ Q → y = c

structure Location (L Q : Submodule ℤ V) (x : V) (s : Finset V) : Prop where
  cell : InCell L x
  points : ∀ c, c ∈ s ↔ Nearest L x c
  different : Different Q s

variable {s : Finset V}

namespace Location

variable (h : Location L Q x s) (tr : Transversal L Q W)
include h tr

omit [InnerProductSpace ℝ V] tr in
lemma same {i : τ} (hc : c ∈ s) (he : c - W i ∈ Q) :
    ∀ y ∈ s, y - W i ∈ Q → y = c :=
  fun y hy hn => h.different _ hc _ hy (by simpa using Q.sub_mem hn he)

lemma off (p : SheetExpansion Q R σ G) (hc : c ∈ s) :
    OffCut R (scale σ (‖x‖ ^ 2 / 2)) (G c) c x := by
  have hm := (h.points c).mp hc
  have he := single_at_nearest hm tr.sub
    (fun y hy => h.different _ hc _ ((h.points y).mpr hy))
  have hh := hm.eq_dist h.cell
  rw [sub_zero] at hh
  rw [← hh]
  exact p.regular _ _ he.1 he.2

theorem distant [FiniteDimensional ℝ V] [DiscreteTopology Q] {i : τ}
    (hn : ¬∃ c ∈ s, c - W i ∈ Q) : ‖x‖ ^ 2 / 2 < cost Q (W i) x := by
  refine lt_of_le_of_ne (cost_lower tr.sub (tr.periods i) h.cell) ?_
  intro he
  obtain ⟨u,hu⟩ := exists_nearest Q (x - W i)
  exact hn ⟨_,(h.points _).mpr (sheet_near tr.sub (tr.periods i) h.cell he.symm hu),
    by simpa using hu.1⟩

open scoped Classical in
omit [InnerProductSpace ℝ V] in
lemma count [Fintype τ] (B : V → ℝ) :
    (∑ i, ∑ c ∈ s, if c - W i ∈ Q then B c else 0) = ∑ c ∈ s, B c := by
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨i,hi⟩ := tr.complete _ ((h.points _).mp hc).1
  rw [sum_eq_single_of_mem i (mem_univ i),if_pos hi]
  intro j _ hj
  exact if_neg (fun e => hj (tr.only e hi))

end Location
end
end PolarHeat
