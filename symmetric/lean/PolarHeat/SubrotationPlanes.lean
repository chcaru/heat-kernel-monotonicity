/-
The zero mode and the two-dimensional nonzero frequency spaces inside the subgroup.
-/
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
variable {K : Subgroup (SO ι)}

namespace Subrotation
variable {r : Realizes S K} {u v : S}

open PDE Module Submodule
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {j : W →ₗᵢ[ℝ] S} {p q : W} {κ : Type} {P : κ → Factor W}

structure Planes (j : W →ₗᵢ[ℝ] S) (P : κ → Factor W) (f : κ → Bool → S) : Prop where
  skewed : S ≤ skew ι
  simple : Simple P
  nonzero : ∀ i, (P i).a ≠ 0
  mult : ∀ i, (P i).m = 2
  commute : ∀ x y, Commute (j x).val (j y).val
  frame : ∀ i, Frame (f i)
  mode : ∀ i t, f i t ∈ modes skewed j (P i).a
  full : ∀ T : Submodule ℝ S, (∀ x, j x ∈ T) → (∀ i t, f i t ∈ T) → T = ⊤

def block (j : W →ₗᵢ[ℝ] S) (f : κ → Bool → S) : Option κ → Submodule ℝ S
  | none => j.toLinearMap.range
  | some i => space (f i)

namespace Planes
variable {f : κ → Bool → S} (d : Planes j P f)
include d

lemma ranks (i) : (finrank ℝ (space (f i)) : ℝ) = (P i).m := by
  rw [space,finrank_span_eq_card (d.frame i).independent,d.mult,Fintype.card_bool]
  norm_num

lemma spectrum (i : Option κ) : block j f i ≤ modes d.skewed j (weight P i) := by
  cases i with
  | none =>
    rintro v ⟨x,rfl⟩
    apply (modes_mem _).mpr
    exact flat_mode (fun y => d.commute y x)
  | some i =>
    apply Submodule.span_le.mpr
    rintro v ⟨t,rfl⟩
    exact d.mode i t

lemma distinct (i k : Option κ) (e : i ≠ k) :
    ¬ (weight P i = weight P k ∨ weight P i = -weight P k) := by
  rcases i with _|i <;> rcases k with _|k
  · contradiction
  · simp [weight,eq_comm,d.nonzero]
  · simp [weight,d.nonzero]
  exact fun h => e (congrArg some (d.simple.distinct _ _ h))

end Planes

end Subrotation

end
end PolarHeat.RotationGroup
