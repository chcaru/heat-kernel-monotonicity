/-
The signed F₄ length orbits, including both specializations of the noncubic D₄ lattices.
-/
import PolarHeat.FourFrame

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}


def short (A B C D : V) (g : V → ℝ) :=
  pair g A B + pair g A C + pair g A D + pair g B C + pair g B D + pair g C D

def long (A B C D : V) (g : V → ℝ) :=
  g ((2:ℝ) • A) + g ((2:ℝ) • B) + g ((2:ℝ) • C) + g ((2:ℝ) • D) +
  pair g A (B+C+D) + pair g A (C+D-B) + pair g A (B+D-C) + pair g A (B+C-D)

def ListData (R : ι → Factor V) (A B C D : V) := ∃ s l : ℝ, 0 ≤ s ∧ 0 ≤ l ∧
  ∀ g : V → ℝ, Function.Even g → mass R g = s * short A B C D g + l * long A B C D g

structure Inside (a b c d : ℝ) : Prop where
  top : a < 1/2
  sum : b+c+d < a
  bc : c < b
  cd : d < c
  end_pos : 0 < d

lemma Quad.inside (h : Quad r u v w z) (hx : InteriorPoint (panels (axes u v w z)) x) :
    Inside ⟪rescale r u,x⟫ ⟪rescale r v,x⟫ ⟪rescale r w,x⟫ ⟪rescale r z,x⟫ := by
  obtain ⟨e1,e2,e3,e4,e5⟩ := h.coordinates hx
  exact ⟨e1,e2,e3,e4,e5⟩

set_option maxHeartbeats 600000 in
lemma ListData.free (h : ListData R A B C D)
    (hx : Inside ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫) : mass R (bad x) = 0 := by
  obtain ⟨s,l,-,-,he⟩ := h
  obtain ⟨ha,hs,hb,hc,hd⟩ := hx
  rw [he _ (bad_even _)]
  have h₁ : short A B C D (bad x) = 0 := by
    unfold short pair
    repeat' first | apply both_zero | apply bad_zero
    all_goals simp only [inner_sub_left,inner_add_left]; linarith
  have h₂ : long A B C D (bad x) = 0 := by
    unfold long pair
    repeat' first | apply both_zero | apply bad_zero
    all_goals simp only [inner_sub_left,inner_add_left,real_inner_smul_left]; linarith
  rw [h₁,h₂,mul_zero,mul_zero,add_zero]
end
end PolarHeat.PDE.Four
