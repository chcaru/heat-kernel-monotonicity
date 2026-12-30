/-
Agreement of smooth germs, hence agreement of all flat derivatives of the leading coefficient.
-/
import PolarHeat.PrincipalAmplitude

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

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open Real Geometry SymmetricPair PDE Module

variable {g : (TangentSpace 𝓘(ℝ,E) x) → Form (TangentSpace 𝓘(ℝ,E) x)} {U : Set (TangentSpace 𝓘(ℝ,E) x)} (w : Window E (R.Exp h x) g U)
include w

theorem principal_germ (a : F)
    (ha : raySet (a : TangentSpace 𝓘(ℝ,E) x) ⊆ U) :
    (fun z : F => principal g z) =ᶠ[𝓝 a] amp ((R.pair h x).roots hf) := by
  have hc : Continuous (fun p : ℝ × F => p.1 • (p.2 : TangentSpace 𝓘(ℝ,E) x)) :=
    continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  obtain ⟨A,B,_,hb,h₁,h₂,h₃⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) (isCompact_singleton (x := a))
    (w.domain.preimage hc) (by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      obtain rfl : z = a := hz
      exact ha ⟨t,ht,rfl⟩)
  filter_upwards [hb.mem_nhds (h₂ rfl)] with z hz
  apply R.principal_flat h x hf w z
  rintro _ ⟨t,ht,rfl⟩
  exact h₃ (show (t,z) ∈ A ×ˢ B from ⟨h₁ ht,hz⟩)

theorem principal_slope (a v : F) (ha : raySet (a : TangentSpace 𝓘(ℝ,E) x) ⊆ U) :
    fderiv ℝ (fun z : F => principal g z) a v =
      amp ((R.pair h x).roots hf) a * ampSlope ((R.pair h x).roots hf) a v := by
  have hd := (w.normalized.principal_smooth.comp F.subtypeₗᵢ.contDiff).differentiable
    (by simp) a
  have ht : Tendsto (fun t : ℝ => a+t • v) (𝓝 0) (𝓝 a) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : ℝ => a+t • v).tendsto 0
  have hr := R.regular_flat h x hf w a (ha (ray_mem _))
  exact (fixed_line hd v).unique ((amp_deriv _ v hr.either).congr_of_eventuallyEq
    (ht.eventually (R.principal_germ h x hf w a ha)))
end Reflections

end
end PolarHeat.Riemann
