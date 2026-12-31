/-
The algebra determines a compact connected rotation subgroup with the prescribed exponential coordinates.
-/
import PolarHeat.StabilizerGenerators
import PolarHeat.IdentitySubgroup

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
variable {K : Subgroup (SO ι)}

structure Realizes (S : Submodule ℝ (Mat ι)) (K : Subgroup (SO ι)) : Prop where
  skewed : S ≤ skew ι
  compact : CompactSpace K
  connected : ConnectedSpace K
  member : ∀ u : Alg ι, u.val ∈ S → expo u ∈ K
  local_mem : ∀ᶠ A : Mat ι in 𝓝 0, ∀ hA : A ∈ skew ι, expo ⟨A,hA⟩ ∈ K → A ∈ S

theorem Constrained.group (h : Constrained S C D) :
    ∃ K : Subgroup (SO ι), Realizes S K := by
  haveI : IsTopologicalGroup (SO ι) := rotations_topological
  let K := stabilizer S C D
  haveI : CompactSpace K := compact_stabilizer S C D
  refine ⟨component K,h.skewed,compact_component K,connected_component K,?_,?_⟩
  · intro u hu
    let f : ℝ → SO ι := fun t => expo (t • u)
    have hf : Continuous f := expo_cont.comp (continuous_id.smul continuous_const)
    have he (t) : f t ∈ K := h.exp_mem (u := t • u) (S.smul_mem t hu)
    simpa [f] using component_curve K hf (by simp [f]) he
  filter_upwards [h.recovers] with A ha
  exact fun hA hx => ha hA (component_le K hx)

end
end PolarHeat.RotationGroup
