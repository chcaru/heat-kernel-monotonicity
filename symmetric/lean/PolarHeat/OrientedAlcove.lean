/-
Orient each restricted root by an alcove containing q. A zero root value allows either sign.
-/
import PolarHeat.ManifoldFaceDisplay

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff

namespace Chamber

variable {γ : ι → V}

structure AtFace (R : ι → Factor V) (γ : ι → V) (q : V) : Prop where
  sign : ∀ i, γ i = (R i).a ∨ γ i = -(R i).a
  bounds : ∀ i, ⟪γ i,q⟫ ∈ Set.Icc (0:ℝ) 1

theorem exists_orientation (h : Line R q d) : ∃ γ : ι → V, AtFace R γ q := by
  let γ := fun i => if 0 ≤ ⟪(R i).a,q⟫ then (R i).a else -(R i).a
  refine ⟨γ,fun i => by simp only [γ]; split <;> simp,?_⟩
  intro i
  have he : ⟪γ i,q⟫ = |⟪(R i).a,q⟫| := by
    unfold γ
    split
    · exact (abs_of_nonneg ‹_›).symm
    rw [inner_neg_left,abs_of_neg (lt_of_not_ge ‹_›)]
  rw [he]
  exact ⟨abs_nonneg _,h.bounds i⟩

namespace AtFace
variable (h : AtFace R γ q)
include h

theorem signed (i) (x : V) : |⟪γ i,x⟫| = |⟪(R i).a,x⟫| := by
  rcases h.sign i with e|e <;> simp [e]

theorem value (i) : |⟪(R i).a,q⟫| = ⟪γ i,q⟫ := by
  rw [← h.signed,abs_of_nonneg (h.bounds i).1]

theorem line (ht : ∀ i, ⟪γ i,q⟫ = 0 ∨ ⟪γ i,q⟫ = 1 → ⟪γ i,d⟫ = 0) :
    Line R q d := by
  refine line_iff.mpr ⟨fun i => (h.value i).trans_le (h.bounds i).2,fun i hi => ?_⟩
  rw [← abs_eq_zero,← h.signed,abs_eq_zero]
  exact ht i (by rwa [← h.value,abs_eq_zero])

end AtFace

end Chamber
end
end PolarHeat.Stratum
