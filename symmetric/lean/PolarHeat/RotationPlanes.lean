/-
A frequency decomposition of the skew matrices. Each nonzero plane is given by its two orthogonal generators.
-/
import PolarHeat.RotationModes
import PolarHeat.FrameDimension
import PolarHeat.JacobiFrame

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE Module Submodule
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {j : W →ₗᵢ[ℝ] Alg ι} {p q : W} {κ : Type} [Fintype κ] {P : κ → Factor W}

structure Planes (j : W →ₗᵢ[ℝ] Alg ι) (P : κ → Factor W) (f : κ → Bool → Alg ι) : Prop where
  simple : Simple P
  nonzero : ∀ i, (P i).a ≠ 0
  mult : ∀ i, (P i).m = 2
  commute : ∀ x y, Commute (j x).val (j y).val
  frame : ∀ i, Frame (f i)
  mode : ∀ i t, Mode j (P i).a (f i t)
  full : ∀ S : Submodule ℝ (Alg ι), (∀ x, j x ∈ S) → (∀ i t, f i t ∈ S) → S = ⊤

def weight (P : κ → Factor W) : Option κ → W
  | none => 0
  | some i => (P i).a

def block (j : W →ₗᵢ[ℝ] Alg ι) (f : κ → Bool → Alg ι) : Option κ → Submodule ℝ (Alg ι)
  | none => j.toLinearMap.range
  | some i => space (f i)

namespace Planes
variable {f : κ → Bool → Alg ι} (d : Planes j P f)
include d
omit [Fintype κ]

lemma ranks (i) : (finrank ℝ (space (f i)) : ℝ) = (P i).m := by
  rw [space,finrank_span_eq_card (d.frame i).independent,d.mult,Fintype.card_bool]
  norm_num

lemma spectrum (i : Option κ) : block j f i ≤ modeSpace j (weight P i) := by
  cases i with
  | none =>
    rintro v ⟨x,rfl⟩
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

end
end PolarHeat.RotationGroup
