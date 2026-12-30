/-
Per-parity minimizing degrees and the unique resonance for three or more spheres.
-/
import PolarHeat.SphereFirstCosts

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

theorem even_min (hs : 0 < s) (h : ∀ i, Even (J i)) (hn : J ≠ 0) :
    2*(s+2) ≤ total s J ∧ (total s J = 2*(s+2) → ∃ i, J = pairDegree i) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hv : pairDegree i ≤ J := by
    intro j
    by_cases e : j = i
    · subst j
      rw [pairDegree,if_pos rfl]
      have := Nat.even_iff.mp (h i)
      change J i ≠ 0 at hi
      by_contra! hu
      have hj : J i = 1 := le_antisymm (Nat.le_of_lt_succ hu) (Nat.one_le_iff_ne_zero.mpr hi)
      simp [hj] at this
    rw [pairDegree,if_neg e]; exact Nat.zero_le _
  obtain ⟨a,b⟩ := total_mono hs hv
  rw [pair_cost] at a b
  exact ⟨a,fun e => ⟨i,(b e.symm).symm⟩⟩

theorem odd_min (hs : 0 < s) (h : ∀ i, Odd (J i)) :
    ((n:ℝ)+1)*(s+1) ≤ total s J ∧ (total s J = ((n:ℝ)+1)*(s+1) → J = 1) := by
  have hv : 1 ≤ J := by
    intro j
    change 1 ≤ J j
    have := Nat.odd_iff.mp (h j)
    omega
  obtain ⟨a,b⟩ := total_mono hs hv
  rw [all_cost] at a b
  exact ⟨a,fun e => (b e.symm).symm⟩

theorem resonance (hs : 1 ≤ s) (hn : 2 ≤ n) :
    2*(s+2) ≤ ((n:ℝ)+1)*(s+1) ∧
      (2*(s+2) = ((n:ℝ)+1)*(s+1) ↔ n = 2 ∧ s = 1) := by
  have ha : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by nlinarith,?_,?_⟩
  · intro he
    have h : (n:ℝ) ≤ 2 := by nlinarith
    have hz : n = 2 := le_antisymm (by exact_mod_cast h) hn
    rw [hz] at he; norm_num at he
    exact ⟨hz,by linarith⟩
  rintro ⟨rfl,rfl⟩; norm_num

end Spheres
end
end PolarHeat.ClassicalType
