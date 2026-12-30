/-
The complete finite level sum, allowing coincidences of any multiplicity.
-/
import PolarHeat.TensorReconstruction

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

variable {B : Fin (n+1) → ℕ} {T : (V → ℝ) →ₗ[ℝ] ℝ}

variable {τ : Type} {D : Spectrum V τ} {F G : V → ℝ}

def expansion (r s : ℝ) (f : Fin (n+1) → V) (S : Finset (Fin (n+1) → ℕ)) :=
  ∑ J ∈ S, (sizeSq s J)⁻¹ • tensor r s f J

def Formula (r s : ℝ) (f : Fin (n+1) → V) {τ : Type} (D : Spectrum V τ) :=
  ∀ e : ℝ, ∃ S : Finset (Fin (n+1) → ℕ),
    (∀ J, J ∈ S ↔ Aligned J ∧ level r s J = rate e) ∧ D.layer (rate e) = expansion r s f S

theorem Pole.formula (p : Pole r s f D T) (hs : 0 < s)
    (hm : ∀ e, D.layer (rate e) ∈ span r s f) : Formula r s f D := by
  classical
  intro e
  let F := D.layer (rate e)
  let P := fun J : Fin (n+1) → ℕ => Aligned J ∧ level r s J = rate e
  obtain ⟨A,hA⟩ := (p.reconstruct hs (hm e)).exists
  refine ⟨A.filter P,fun J => ?_,?_⟩
  · rw [mem_filter]
    refine ⟨And.right,fun hj => ⟨?_,hj⟩⟩
    by_contra hn
    have hz : dual r s f T J F = 0 := by
      rw [show F = _ from hA.symm,map_sum]
      refine sum_eq_zero fun B hb => ?_
      rw [map_smul]
      by_cases h : Aligned B
      · rw [p.pairing hs _ h,if_neg (show J ≠ B from fun e => hn (e ▸ hb)),smul_zero]
      simp [p.coeff_layer,Set.indicator,h]
    simp [F,p.coeff_layer,Set.indicator,hj] at hz
    exact (size_pos hs J).ne' hz
  rw [expansion,sum_filter]
  refine hA.symm.trans (sum_congr rfl fun J _ => ?_)
  simp [p.coeff_layer,Set.indicator,ite_smul]

end Spheres
end
end PolarHeat.ClassicalType
