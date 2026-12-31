/-
Spectral data on a maximal commuting family of horizontal matrices. The nonzero multiplicities may vary.
-/
import PolarHeat.TwistedGeodesic
import PolarHeat.RotationEmbedding

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
namespace Twist
variable {r : Twist S}

open PDE Module Submodule
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {j : W →ₗᵢ[ℝ] S} {κ : Type} {Q : κ → Factor W} {F : κ → Submodule ℝ S} {u v : S}

structure Parts (j : W →ₗᵢ[ℝ] S) (Q : κ → Factor W) (F : κ → Submodule ℝ S) : Prop where
  skewed : S ≤ skew ι
  simple : Simple Q
  nonzero : ∀ i, (Q i).a ≠ 0
  ranks : ∀ i, (finrank ℝ (F i) : ℝ) = (Q i).m
  commute : ∀ x y, Commute (j x).val (j y).val
  mode : ∀ i, F i ≤ Subrotation.modes skewed j (Q i).a
  full : ∀ T : Submodule ℝ S, (∀ x, j x ∈ T) → (∀ i, F i ≤ T) → T = ⊤

def part (j : W →ₗᵢ[ℝ] S) (F : κ → Submodule ℝ S) : Option κ → Submodule ℝ S
  | none => j.toLinearMap.range
  | some i => F i

namespace Parts
variable (d : Parts j Q F)
include d

lemma spectrum (i : Option κ) : part j F i ≤ Subrotation.modes d.skewed j (weight Q i) := by
  cases i with
  | none =>
    rintro v ⟨x,rfl⟩
    apply (Subrotation.modes_mem _).mpr
    exact flat_mode (fun y => d.commute y x)
  | some i => exact d.mode i

lemma distinct (i k : Option κ) (e : i ≠ k) :
    ¬ (weight Q i = weight Q k ∨ weight Q i = -weight Q k) := by
  rcases i with _|i <;> rcases k with _|k
  · contradiction
  · simp [weight,eq_comm,d.nonzero]
  · simp [weight,d.nonzero]
  exact fun h => e (congrArg some (d.simple.distinct _ _ h))

end Parts

end Twist

end
end PolarHeat.RotationGroup
