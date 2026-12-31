/-
The isometric inclusion transfers rotation modes to a skew matrix submodule.
-/
import PolarHeat.SubrotationExp
import PolarHeat.RotationPlanes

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
    {j : W →ₗᵢ[ℝ] S} {p q : W} {κ : Type} [Fintype κ] {P : κ → Factor W}

def into (b : S ≤ skew ι) : S →ₗᵢ[ℝ] Alg ι where
  toLinearMap := Submodule.inclusion b
  norm_map' _ := rfl

def modes (b : S ≤ skew ι) (j : W →ₗᵢ[ℝ] S) (p : W) : Submodule ℝ S :=
  (modeSpace ((into b).comp j) p).comap (into b).toLinearMap

lemma modes_mem (b : S ≤ skew ι) :
    u ∈ modes b j p ↔ Mode ((into b).comp j) p (into b u) := Iff.rfl

lemma modes_perp (b : S ≤ skew ι) (h : u ∈ modes b j p) (g : v ∈ modes b j q)
    (hn : ¬ (p = q ∨ p = -q)) : ⟪u,v⟫ = 0 := by
  rw [← (into b).inner_map_map u v]
  exact Mode.perp (j := (into b).comp j) (u := into b u) (v := into b v) (p := p) (q := q) ((modes_mem b).mp h) ((modes_mem b).mp g) hn

lemma modes_value (b : S ≤ skew ι) (h : u ∈ modes b j p) (x : W) :
    middle (j x).val u.val = Real.sinc (Real.pi * ⟪p,x⟫) • u.val :=
  Mode.value (j := (into b).comp j) (u := into b u) (p := p) ((modes_mem b).mp h) x

end Subrotation

end
end PolarHeat.RotationGroup
