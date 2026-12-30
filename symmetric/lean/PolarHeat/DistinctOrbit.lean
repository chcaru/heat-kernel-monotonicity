/-
Orbit averages count each distinct weight equally, including weights with a stabilizer.
-/
import PolarHeat.WeylAverage

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

def orbitSet (R : ι → Factor V) [Finite (group R)] (v : V) : Finset V :=
  (Set.finite_range (fun k : group R => k.val v)).toFinset

lemma in_orbit [Finite (group R)] : u ∈ orbitSet R v ↔ u ∈ orbit R v :=
  Set.Finite.mem_toFinset _

lemma orbit_pos [Finite (group R)] (v : V) : 0 < ((orbitSet R v).card:ℝ) := by
  exact_mod_cast (Finset.card_pos.mpr (show (orbitSet R v).Nonempty from
    ⟨v,in_orbit.mpr (orbit_self R v)⟩))

variable [Fintype (group R)]

theorem orbit_sum [AddCommMonoid Z] (v : V) (k : group R) (g : V → Z) :
    ∑ x ∈ orbitSet R v, g (k.val x) = ∑ x ∈ orbitSet R v, g x :=
  sum_nbij' k.val k.val.symm
    (fun _ h => in_orbit.mpr (orbit_step k (in_orbit.mp h)))
    (fun _ h => in_orbit.mpr (orbit_step k⁻¹ (in_orbit.mp h)))
    (fun x _ => k.val.symm_apply_apply x) (fun x _ => k.val.apply_symm_apply x)
    (fun _ _ => rfl)

theorem distinct_average (u : V) (g : V → ℝ) :
    ((orbitSet R u).card:ℝ) * average R u g = ∑ x ∈ orbitSet R u, g x := by
  have he : (∑ x ∈ orbitSet R u, average R x g) =
      ((orbitSet R u).card:ℝ) * average R u g := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => by rw [average_orbit (in_orbit.mp hx)]
  rw [← he]
  simp only [average_apply,← mul_sum]
  rw [sum_comm]
  simp_rw [orbit_sum]
  exact average_const (R := R) u _

end
end PolarHeat.Harmonic
