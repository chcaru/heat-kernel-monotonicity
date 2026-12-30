/-
A complex linear functional reads off one frequency of a finite orbit sum.
-/
import PolarHeat.ExponentialOrbits

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Classical in
theorem character_probe (u : V) :
    ∃ P : (V → ℂ) →ₗ[ℂ] ℂ, ∀ v : V, P (exponential v) = if u = v then 1 else 0 := by
  obtain ⟨T,h⟩ := test_characters (fun v : V => if u = v then 1 else 0)
  refine ⟨T.comp (LinearMap.funLeft ℂ ℂ Multiplicative.toAdd),fun v => ?_⟩
  exact h v

open Classical in
def extract (u : V) : (V → ℂ) →ₗ[ℂ] ℂ := Classical.choose (character_probe u)

open Classical in
lemma extract_exp (u v : V) : extract u (exponential v) = if u = v then 1 else 0 :=
  Classical.choose_spec (character_probe u) v

variable [Finite (group R)]

open Classical in
theorem extract_orbit (u v : V) : extract u (orbitSum R v) = if u ∈ orbit R v then 1 else 0 := by
  rw [orbitSum,map_sum]
  simp [extract_exp,in_orbit]

end
end PolarHeat.Harmonic
