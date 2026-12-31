/-
The Lie-group universal covering of the real rotation matrices, with its two-point fibers and bi-invariant Riemannian metric.
-/
import PolarHeat.SpinHeat
import PolarHeat.SpinDouble
import PolarHeat.LieGroupCover

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

open Riemann MeasureTheory
variable {X : Type} [MetricSpace X] [ChartedSpace (Alg (Row n k)) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg (Row n k)) x)]
    {a : X ≃ SO (Row n k)}

open Deck
variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    {p : Y → X}

set_option maxHeartbeats 550000 in
theorem Model.spin_group [Subsingleton (Fin k)] (m : Model a) (hn : 3 ≤ n) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : ChartedSpace (Alg (Row n k)) Z)
      (_ : RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,Alg (Row n k)) z)) (_ : Group Z)
      (proj : Z →* SO (Row n k)),
      Riemann.Symmetric (Alg (Row n k)) Z ∧ SimplyConnectedSpace Z ∧ SmoothCover (Alg (Row n k)) (a.symm ∘ proj) ∧
      LieGroup 𝓘(ℝ,Alg (Row n k)) ∞ Z ∧ (∀ x : Z, Isometry (fun y => x * y)) ∧
      (∀ x : Z, Isometry (fun y => y * x)) ∧
      ∀ A : SO (Row n k), Nonempty (Bool ≃ {z // proj z = A}) := by
  obtain ⟨Z,_,_,_,p,s,c,h⟩ := m.spin_exists hn
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  letI := a.group
  obtain ⟨lg,l,r⟩ := m.lie
  obtain ⟨gr,F,he,g,h₁,h₂⟩ := c.group (segments (Alg (Row n k))) l r
  let f : X ≃* SO (Row n k) := a.mulEquiv
  let proj := f.toMonoidHom.comp F
  have e : a.symm ∘ proj = p := by ext1 z; exact (a.symm_apply_apply _).trans (congrFun he z)
  refine ⟨Z,_,_,_,gr,proj,s,h,e.symm ▸ c,g,h₁,h₂,fun A => ?_⟩
  have hA : {z | proj z = A} = {z | p z = a.symm A} := by
    ext z
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,← e,Function.comp_apply,a.symm.injective.eq_iff]
  obtain ⟨e'⟩ := m.spin_double hn c.metric (a.symm A)
  exact ⟨e'.trans (Equiv.setCongr hA.symm)⟩

end
end PolarHeat.RotationGroup
