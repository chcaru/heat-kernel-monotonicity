/-
Transfer decay and domination to the manifold chart.
-/
import PolarHeat.ErrorFades
import PolarHeat.ErrorStep
import PolarHeat.MotionDerivative
import PolarHeat.ControlledResidual

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable {g : T → Form T} {U : Set T} {χ : T → ℝ}
    {f : ℝ → T → ℝ} {n : ℕ} {t : ℝ}

namespace Window

variable (w : Window E φ g U)

include w
variable {j b l : ℕ}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem push_fades (c : Truncation χ) (hs : tsupport χ ⊆ U)
    (ho : ∀ s a, a ∉ tsupport χ → f s a = 0) (hf : Fades f) :
    Fades (push φ U f) := by
  constructor
  · intro s ht y
    by_cases hy : y ∈ φ '' U
    · obtain ⟨a,ha,rfl⟩ := hy
      exact w.at_parameter ha (hf.1 s ht a)
    apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (w.off c ho hy hs)] with z hz
    exact hz z.1
  intro ε hε
  filter_upwards [hf.2 ε hε] with s hh y
  by_cases hy : y ∈ φ '' U
  · obtain ⟨a,ha,rfl⟩ := hy
    rw [w.value ha]
    exact hh a
  simpa [push,hy] using hε.le

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem push_control (c : Truncation χ) (hs : tsupport χ ⊆ U)
    (hf : ErrorForm U χ n j f) (hn : j + b < n) (l : ℕ) :
    Controlled (push φ U f) (push φ U (cutoff g χ l)) b := by
  obtain ⟨R,hR,hr⟩ := hf.dominates w.normalized c hs hn l
  refine ⟨R,hR,?_⟩
  filter_upwards [hr] with s hh y
  by_cases hy : y ∈ φ '' U
  · obtain ⟨a,ha,rfl⟩ := hy
    rw [w.value ha,w.value ha]
    exact hh a
  simp only [push,if_neg hy,abs_zero,mul_zero,zero_add]
  exact (Real.exp_pos _).le

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma motion (e : Motion E φ) (hf : ErrorForm U χ n j f) :
    ErrorForm U χ n (j+1) (e.slope U f) :=
  hf.step w.domain (fun _ ha => e.field_smooth w ha)
end Window
end
end PolarHeat.Riemann
