/-
Exact support of the first positive level, with both families included in a tie.
-/
import PolarHeat.SphereQuadratics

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

theorem first_set (hs : 1 ≤ s) (hn : 2 ≤ n) :
    Aligned J ∧ total s J = 2*(s+2) ↔
      J ∈ pairSet n ∨ (n = 2 ∧ s = 1) ∧ J = 1 := by
  have hp : 0 < s := by linarith
  obtain ⟨hl,he⟩ := resonance hs hn
  constructor
  · rintro ⟨ha,hb⟩
    rcases ha with h|h
    · have h₀ : J ≠ 0 := by
        intro e
        simp [e,total,eigen] at hb
        linarith
      obtain ⟨i,rfl⟩ := (even_min hp h h₀).2 hb
      exact .inl (mem_image_of_mem _ (mem_univ i))
    obtain ⟨hc,hd⟩ := odd_min hp h
    have h' := hl.antisymm (hc.trans_eq hb)
    exact .inr ⟨he.mp h',hd (hb.trans h')⟩
  rintro (h|⟨ht,rfl⟩)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    refine ⟨.inl (fun j => ?_),pair_cost s i⟩
    rw [pairDegree]
    split <;> norm_num
  exact ⟨.inr (fun _ => by simp), (all_cost s n).trans (he.mpr ht).symm⟩

theorem minimum_level (_hr : 0 < r) (hs : 1 ≤ s) (hn : 2 ≤ n) :
    rate (minimum n r 0 s) = (π^2/r)*(2*(s+2)) := by
  have h : vectorPrice n 0 s ≤ halfPrice n 0 s := by
    unfold vectorPrice halfPrice
    simp
    linarith [(resonance hs hn).1]
  rw [rate,minimum,min_eq_left h,vectorPrice]
  ring

end Spheres
end
end PolarHeat.ClassicalType
