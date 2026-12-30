/-
Signed axes, including non-involutions, preserve all cube periods and normalize the Weyl group.
-/
import PolarHeat.ExtraFromMass
import PolarHeat.CubeList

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

variable {T : V ≃ₗᵢ[ℝ] V}

lemma signed_inverse (h : SignedAxes f T) : SignedAxes f T⁻¹ := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.symm,fun i => ?_⟩
  rcases hp (p.symm i) with he|he
  · left
    apply T.injective
    simp [he]
  right
  apply T.injective
  simp [he]

lemma signed_cube (h : SignedAxes f T) : ∀ z ∈ cube f, T z ∈ cube f := by
  obtain ⟨p,hp⟩ := h
  intro z hz
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    have hu : f (p i) ∈ cube f := Submodule.subset_span (Set.mem_range_self _)
    rcases hp i with he|he
    · rwa [he]
    rw [he]; exact (cube f).neg_mem hu
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add];exact (cube f).add_mem hi hj
  | smul _ _ _ hi => rw [map_zsmul];exact (cube f).smul_mem _ hi

lemma conjugates (c : Simple R) (ha : InvariantMass R T) :
    ∀ A ∈ group R, T*A*T⁻¹ ∈ group R := by
  obtain ⟨p,he⟩ := c.permutes ha
  intro A hA
  refine group.generate (P := fun A => T*A*T⁻¹ ∈ group R) (by simp) ?_ hA
  intro i B _ ht
  have hm : Harmonic.reflect (T (R i).a) ∈ group R := group.root_mem ⟨p i,(he i).2⟩
  rw [← mul_assoc,← refl_conjugate,mul_assoc,mul_assoc]
  exact (group R).mul_mem hm ht

end Spheres
end
end PolarHeat.ClassicalType
