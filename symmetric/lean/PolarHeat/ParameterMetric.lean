/-
The induced tensor in arbitrary ambient coordinates, including the centered differential.
-/
import PolarHeat.InducedMetric
import PolarHeat.ChartDifferential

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

namespace Parameters

variable (s : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ)

variable (E) in
def localMap (φ : T → X) (x : X) : T → E := chartAt E x ∘ φ

include s

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma smooth (hx : φ a ∈ (chartAt E x).source) :
    ContDiffAt ℝ ∞ (localMap E φ x) a := by
  have hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x) (φ a) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds hx)
  exact contMDiffAt_iff_contDiffAt.mp (hh.comp a (s a))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma differential (a : T) (v : T) :
    fderiv ℝ (localMap E φ (φ a)) a v =
      mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ a v := by
  have hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (φ a)) (φ a) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E (φ a)).open_source.mem_nhds (mem_chart_source _ _))
  have hd := mfderiv_comp a (hh.mdifferentiableAt (by simp)) ((s a).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,chart_differential] at hd
  exact DFunLike.congr_fun hd v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem induced_local (hx : φ a ∈ (chartAt E x).source) (u v : T) :
    chartForm x (localMap E φ x a) (fderiv ℝ (localMap E φ x) a u)
      (fderiv ℝ (localMap E φ x) a v) = induced E φ a u v := by
  let C := chartAt E x
  let A := localMap E φ x
  have he : C.symm ∘ A =ᶠ[𝓝 a] φ := by
    filter_upwards [(s a).continuousAt.eventually (C.open_source.mem_nhds hx)] with y hy
    exact C.left_inv hy
  have hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.symm (A a) :=
    contMDiffOn_chart_symm.contMDiffAt (C.open_target.mem_nhds (C.map_source hx))
  have hm : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,E) A a :=
    mdifferentiableAt_iff_differentiableAt.mpr ((smooth s hx).differentiableAt (by simp))
  have hd := mfderiv_comp a (hh.mdifferentiableAt (by simp)) hm
  rw [he.mfderiv_eq,mfderiv_eq_fderiv] at hd
  change ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.symm (A a) (fderiv ℝ A a u),
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.symm (A a) (fderiv ℝ A a v)⟫ = _
  have hl (w : T) : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.symm (A a) (fderiv ℝ A a w) =
      mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ a w := (DFunLike.congr_fun hd w).symm
  rw [hl,hl,show C.symm (A a) = φ a from C.left_inv hx]
  rfl
end Parameters
end
end PolarHeat.Riemann
