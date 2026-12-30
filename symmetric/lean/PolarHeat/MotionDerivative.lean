/-
Compute derivatives of the transplant along any of the isometry groups, including outside the chart.
-/
import PolarHeat.MotionField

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

variable (e : Motion E φ)

namespace Motion

def slope (U : Set T) (f : ℝ → T → ℝ) (t : ℝ) (a : T) :=
  fderiv ℝ (f t) a (e.field U a)

variable (w : Window E φ g U)
include w

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma center (ha : a ∈ U) (hf : DifferentiableAt ℝ (f t) a) :
    HasDerivAt (fun r => Window.push φ U f t (e.e r (φ a))) (e.slope U f t a) 0 := by
  have he : e.lift U 0 a = a := by rw [lift,e.zero,w.one.leftInvOn_invFunOn ha]
  have hh : DifferentiableAt ℝ (fun r => e.lift U r a) 0 :=
    ((e.lift_smooth w ha).comp (f := fun r : ℝ => (r,a)) 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hg := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh.hasDerivAt he.symm
  refine hg.congr_of_eventuallyEq ?_
  have hv : φ '' U ∈ 𝓝 (φ a) := by
    rw [← open_of_surjective (w.smooth a) ((w.regular ha).onto w.smooth)]
    exact image_mem_map (w.domain.mem_nhds ha)
  have hc : Continuous (fun r => e.e r (φ a)) :=
    e.continuous.comp (continuous_id.prodMk continuous_const)
  have h₀ := hc.tendsto 0
  rw [e.zero] at h₀
  filter_upwards [h₀.eventually hv] with r hr
  change e.e r (φ a) ∈ φ '' U at hr
  rw [Window.push,if_pos hr]; rfl

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem slope_eq (c : Truncation χ) (hs : tsupport χ ⊆ U) (ho : ∀ t y, y ∉ tsupport χ → f t y = 0)
    (hf : ∀ a ∈ U, DifferentiableAt ℝ (f t) a) (y : X) (s : ℝ) :
    HasDerivAt (fun r => Window.push φ U f t (e.e r y))
      (Window.push φ U (e.slope U f) t (e.e s y)) s := by
  have hi (x : X) : HasDerivAt (fun r => Window.push φ U f t (e.e r x))
      (Window.push φ U (e.slope U f) t x) 0 := by
    by_cases hx : x ∈ φ '' U
    · obtain ⟨a,ha,rfl⟩ := hx
      rw [w.value ha]
      exact e.center w ha (hf _ ha)
    rw [show Window.push φ U (e.slope U f) t x = 0 by simp [Window.push,hx]]
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    have hc : Continuous (fun r => e.e r x) := e.continuous.comp (continuous_id.prodMk continuous_const)
    have hh := hc.tendsto 0
    rw [e.zero] at hh
    filter_upwards [hh.eventually (w.off c ho hx hs)] with r hr using hr t
  have h := (hi (e.e s y)).comp_of_eq s ((hasDerivAt_id' s).sub_const s) (by simp)
  simpa only [Function.comp_def,← e.add,sub_add_cancel,mul_one] using! h
end Motion
end
end PolarHeat.Riemann
