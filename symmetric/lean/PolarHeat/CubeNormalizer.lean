/-
The absolute radial density and both symmetry groups for any signed cube automorphism.
-/
import PolarHeat.AllSignedAxes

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

theorem cube_extra {N : ι → ℕ} (c : Simple R) (hn : Natural R N)
    (h : CubeList R (rescale r ∘ f)) (ht : SignedAxes f T) :
    Extra R (cube f) N T := by
  have ha := h.invariant (ht.dual r)
  have hb := h.invariant ((signed_inverse ht).dual r)
  obtain ⟨p,he⟩ := c.permutes ha
  refine ⟨fun z => ⟨signed_cube ht z,fun hz => ?_⟩,fun A =>
    ⟨conjugates c ha A,fun hA => ?_⟩,fun x => ?_⟩
  · simpa using signed_cube (signed_inverse ht) _ hz
  · simpa [mul_assoc] using conjugates c hb _ hA
  symm
  apply Fintype.prod_equiv p
  intro i
  have hh : N i = N (p i) := by
    exact_mod_cast ((hn i).trans ((he i).1.trans (hn (p i)).symm))
  rcases (he i).signs x with ⟨_,hv⟩|⟨_,hv⟩ <;> simp [hv,hh]

end Spheres
end
end PolarHeat.ClassicalType
