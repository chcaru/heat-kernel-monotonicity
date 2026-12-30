/-
From an involutive lattice symmetry of the weighted root list to the extended polar action.
-/
import PolarHeat.ExtraSymmetry
import PolarHeat.RootMass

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

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

theorem mass_extra {d : ι → ℕ} (c : Simple R) (hn : Natural R d)
    (ha : InvariantMass R T) (hi : T*T = 1) (hp : ∀ z ∈ L, T z ∈ L) : Extra R L d T := by
  obtain ⟨p,he⟩ := c.permutes ha
  have hu : T⁻¹ = T := inv_eq_of_mul_eq_one_right hi
  have hb (A : V ≃ₗᵢ[ℝ] V) (hA : A ∈ group R) : T*A*T⁻¹ ∈ group R := by
    refine group.generate (P := fun A => T*A*T⁻¹ ∈ group R) (by simp) ?_ hA
    intro i B _ ht
    have hm : Harmonic.reflect (T (R i).a) ∈ group R := group.root_mem ⟨p i,(he i).2⟩
    rw [← mul_assoc,← refl_conjugate,mul_assoc,mul_assoc]
    exact (group R).mul_mem hm ht
  refine ⟨fun z => ⟨hp z,fun hz => ?_⟩,fun A => ⟨hb A,fun hA => ?_⟩,fun x => ?_⟩
  · have hh := hp _ hz
    change (T*T) z ∈ L at hh
    rwa [hi] at hh
  · have ht := hb _ hA
    rwa [hu,← mul_assoc,← mul_assoc,hi,one_mul,mul_assoc,hi,mul_one] at ht
  symm
  apply Fintype.prod_equiv p
  intro i
  have hh : d i = d (p i) := by
    exact_mod_cast ((hn i).trans ((he i).1.trans (hn (p i)).symm))
  rcases (he i).signs x with ⟨_,hv⟩|⟨_,hv⟩ <;> simp [hv,hh]

end
end PolarHeat.ClassicalType
