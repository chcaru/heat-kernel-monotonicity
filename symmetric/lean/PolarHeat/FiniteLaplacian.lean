/-
The intrinsic negative Laplacian acts symmetrically on every stable space.
-/
import PolarHeat.SmoothLaplacian
import PolarHeat.SymmetricRestriction
import PolarHeat.LaplacianIsometry

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [MeasurableSpace X] {μ : Measure X}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {j : H →ₗ[ℝ] C(X,ℝ)}

variable [BorelSpace X] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem System.laplace (p : System μ W j) (h : Stable E W) (hμ : Walk.Invariant μ)
    (S : Symmetries X) (hj : Joined X) :
    ∃ A : H →ₗ[ℝ] H, A.IsSymmetric ∧ ∀ u x, j (A u) x = -laplacian E (j u) x := by
  have ht (u : H) := twice_smooth (h.smooth _ (p.mem u))
  let L : H →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun u x => -laplacian E (j u) x
      map_add' := by
        intro a b
        rw [map_add]
        funext x
        change -laplacian E (fun y => j a y + j b y) x = _
        rw [laplacian_add (ht a) (ht b),neg_add]
        rfl
      map_smul' := by
        intro c a
        simp only [map_smul,RingHom.id_apply]
        funext x
        change -laplacian E (fun y => c * j a y) x = c * -laplacian E (j a) x
        rw [laplacian_smul (ht a),mul_neg] }
  refine p.restrict L (Bridge.EquivariantPair.exchange ?_ S hj)
  intro e x y
  have he : (j (value j (e x)) ∘ e : X → ℝ) = j (value j x) :=
    funext fun z => p.gram h hμ e x z
  change -laplacian E (j (value j (e x))) (e y) = -laplacian E (j (value j x)) y
  rw [← Change.laplace E E e y (ht _),he]

end
end PolarHeat.Riemann.Modes
