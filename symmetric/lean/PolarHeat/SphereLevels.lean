/-
All scaled energies, with multiplicity s equal to sphere dimension minus one.
-/
import PolarHeat.SphereFrequency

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

def eigen (s : ℝ) (j : ℕ) := (j:ℝ)*(j+s)
def total (s : ℝ) (J : Fin (n+1) → ℕ) := ∑ i, eigen s (J i)
def level (r s : ℝ) (J : Fin (n+1) → ℕ) := π^2 / r * total s J

theorem level_eq {ρ : ℝ} (hr : r = (π*ρ)^2) (s : ℝ) (J : Fin (n+1) → ℕ) :
    level r s J = (∑ i, (J i:ℝ)*(J i+s)) / ρ^2 := by
  rw [level,hr,mul_pow,div_mul_eq_div_div,div_self (pow_ne_zero _ pi_ne_zero)]
  unfold total eigen
  ring

theorem dispersion (h : Weights r 0 s f R) (he : ∀ i, 2 * magnitude f x i = J i) :
    rate (energy R x) = level r s J := by
  have hp := h.positive
  have ha : 4 * (r * energy R x) = total s J := by
    rw [h.formula,price,zero_div,zero_mul,add_zero,total,Finset.mul_sum,
      mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [eigen,← he i]
    ring
  rw [rate,level,← ha]
  field_simp
  ring

theorem frequency_level (h : Weights r 0 s f R) (J : Fin (n+1) → ℕ) :
    rate (energy R (frequency r f J)) = level r s J := by
  apply dispersion h
  intro i
  rw [magnitude,coordinates h.toChart,abs_of_nonneg (by positivity)]
  ring

end Spheres
end
end PolarHeat.ClassicalType
