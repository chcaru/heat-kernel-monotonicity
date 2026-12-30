/-
Character degrees convert each phase to a nonnegative integral multiple of the angle.
-/
import PolarHeat.SpherePacketSum
import PolarHeat.SphereParity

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

variable {A : Packet V} {S : Finset (Fin (n+1))}

def cosTensor (r : ℝ) (f : Fin (n+1) → V) (J : Fin (n+1) → ℕ) (x : V) :=
  ∏ i, cos ((J i:ℝ)*(π*entry r f x i))

theorem cos_form (hv : integerOn (even f) x) (r : ℝ) :
    ∃ J, Aligned J ∧ (fun y => ∏ i, cos (phase r f y x i)) = cosTensor r f J := by
  obtain ⟨J,hJ,he⟩ := degrees hv
  refine ⟨J,hJ,?_⟩
  funext y
  refine prod_congr rfl fun i _ => ?_
  rw [phase,← he i,magnitude]
  rcases le_total 0 ⟪x,f i⟫ with h|h
  · rw [abs_of_nonneg h];congr 1;ring
  rw [abs_of_nonpos h,← cos_neg (2*π*⟪x,f i⟫*entry r f y i)]
  congr 1
  ring

end Spheres
end
end PolarHeat.ClassicalType
