/-
Transport the root action with either choice of orientation, using the derivative at zero of the given exponential.
-/
import PolarHeat.RootFlow

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ)
    (e : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (q.expo 0))
    (he : ∀ w : q.J.E, mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) q.expo 0 w = e w)
include h he

open Real
attribute [local instance] tangentFinite

omit [FiniteDimensional ℝ V] in
set_option maxHeartbeats 600000 in
theorem realize_root {i : ι} {z : q.J.E} (hz : z ∈ q.J.root i) :
    ∃ g, q.RootFlow e R.s i z g := by
  let x := q.expo 0
  let M := R.pair h x
  let F := (e.toLinearIsometry.comp q.J.axis).range
  let a := (e.toLinearIsometry.comp q.J.axis).equivRange
  have hf : M.Flat F := R.intrinsic_flat h q e he
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  obtain ⟨r⟩ := R.roots_agree h q e he
  let j := r.index i
  have hv : e z ∈ M.joint j.val :=
    (R.frames_agree h q e he).maps (M.simple hf) (r.sign i) hz
  have hc (v : V) : (fun t : ℝ => q.expo (t • q.J.axis v)) =
      fun t : ℝ => R.Exp h x (t • (a v : TangentSpace 𝓘(ℝ,E) x)) := by
    funext t
    rw [R.agree h q e he,map_smul]
    rfl
  rcases r.sign i with hu|hu
  · obtain ⟨g,hg,h₀,hs,b⟩ := R.root_fields h hf j hv
    refine ⟨g,hg,h₀,hs,fun v => ?_⟩
    have ha : ⟪M.weight hf j,a v⟫ = π * ⟪(Q i).a,v⟫ := by
      rw [← M.pairing]
      change a (Q i).a = (M.roots hf j).a at hu
      rw [← hu,a.inner_map_map]
    rw [hc,← ha]
    exact b (a v)
  obtain ⟨g,hg,h₀,hs,b⟩ := R.root_fields h hf j ((M.joint j.val).neg_mem hv)
  refine ⟨g,hg,h₀,hs,fun v => RotationField.sign ?_⟩
  have ha : ⟪M.weight hf j,a v⟫ = -(π * ⟪(Q i).a,v⟫) := by
    rw [← M.pairing]
    change a (Q i).a = -(M.roots hf j).a at hu
    rw [neg_eq_iff_eq_neg.mp hu.symm,inner_neg_left,a.inner_map_map,mul_neg]
  rw [hc,← ha]
  exact b (a v)

end Reflections

end
end PolarHeat.Riemann
