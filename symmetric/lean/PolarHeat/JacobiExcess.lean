/-
The radial transport term is exactly minus the logarithmic Jacobi amplitude slope.
-/
import PolarHeat.RadialExcess
import PolarHeat.ExponentialRows
import PolarHeat.FlatTraceFrame
import PolarHeat.MetricWindow
import PolarHeat.JacobiField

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

theorem excess_formula (a : F) (ha : (a:(TangentSpace 𝓘(ℝ,E) x)) ∈ U) :
    excess g a = -ampSlope ((R.pair h x).roots hf) a a := by
  let M := R.pair h x
  let k : M.TraceIndex F → ℝ := Sum.elim (fun _ => 0)
    (fun p => ⟪(M.roots hf p.1).a,a⟫)
  have hu : ∀ i, ‖M.traceVector F i‖ = 1 := by
    rintro (i|⟨i,j⟩) <;> exact ortho_norm _ _
  have hr : ∀ᶠ v in 𝓝 (a:(TangentSpace 𝓘(ℝ,E) x)), g v v = innerSL ℝ v :=
    (w.domain.eventually_mem ha).mono fun v hv => w.radial v hv
  have ht : Tendsto (fun t : ℝ => t • (a:(TangentSpace 𝓘(ℝ,E) x))) (𝓝 1) (𝓝 (a:(TangentSpace 𝓘(ℝ,E) x))) := by
    simpa using! (continuous_id.smul continuous_const :
      Continuous (fun t : ℝ => t • (a:(TangentSpace 𝓘(ℝ,E) x)))).tendsto 1
  have he (i : M.TraceIndex F) : ∀ᶠ t : ℝ in 𝓝 1, g (t • (a:(TangentSpace 𝓘(ℝ,E) x))) (M.traceVector F i) =
      sinc (π*(t*k i))^2 • innerSL ℝ (M.traceVector F i) := by
    filter_upwards [ht.eventually (w.domain.mem_nhds ha)] with t hm
    rw [w.pull hm]
    cases i with
    | inl i =>
      simp only [k,Sum.elim_inl,mul_zero,sinc_zero,one_pow,one_smul]
      exact R.flat_row h x _ hf (t • a) (ortho_mem _ i)
    | inr p =>
      simp only [k,Sum.elim_inr]
      simpa only [real_inner_smul_right] using! R.root_row h x _ hf (t • a) p.1 (ortho_mem _ p.2)
  rw [w.normalized.trace_excess hr (M.trace_family hf) hu he,ampSlope,Fintype.sum_sum_type,
    Fintype.sum_sigma,← Finset.sum_neg_distrib]
  simp only [k,Sum.elim_inl,Sum.elim_inr,mul_zero,Finset.sum_const_zero,zero_add,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by
    change (finrank ℝ (M.joint i.1) : ℝ) * _ =
      -((finrank ℝ (M.joint i.1) : ℝ) / 2 * fSlope ⟪(M.roots hf i).a,a⟫ * ⟪(M.roots hf i).a,a⟫)
    ring
end Reflections

end
end PolarHeat.Riemann
