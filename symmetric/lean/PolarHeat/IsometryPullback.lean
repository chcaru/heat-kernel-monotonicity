/-
The full metric pullback rule and invertibility of the derivative in overlapping charts.
-/
import PolarHeat.IsometryOverlap

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace Change
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {X Y : Type} [MetricSpace X] [MetricSpace Y] [ChartedSpace E X] [ChartedSpace F Y]



variable {x : X} {y : Y} {e : X ≃ᵢ Y} {z : E}

lemma inverse_in (hz : z ∈ (transition E F e x y).source) :
    transition E F e x y z ∈ (transition F E e.symm y x).source := by
  rw [in_overlap,image_eq hz,e.symm_apply_apply]
  exact ⟨(chartAt F y).map_source (in_overlap.mp hz).2,
    (chartAt E x).map_target (in_overlap.mp hz).1⟩

end Change

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]


variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]


namespace Change

variable {y : Y} {e : X ≃ᵢ Y} {z : E}

theorem pullback (hz : z ∈ (transition E F e x y).source) (u v : E) :
    chartForm y (transition E F e x y z)
      (fderiv ℝ (transition E F e x y) z u) (fderiv ℝ (transition E F e x y) z v) =
      chartForm x z u v := by
  let P := transition E F e x y
  obtain ⟨h1,h2⟩ := in_overlap.mp hz
  have h3 : P z ∈ (chartAt F y).target := (chartAt F y).map_source h2
  have hX : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z :=
    (contMDiffOn_chart_symm (n := ∞) |>.contMDiffAt ((chartAt E x).open_target.mem_nhds h1)).mdifferentiableAt (by simp)
  have hY : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F y).symm (P z) :=
    (contMDiffOn_chart_symm (n := ∞) |>.contMDiffAt ((chartAt F y).open_target.mem_nhds h3)).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) P z :=
    mdifferentiableAt_iff_differentiableAt.mpr ((regular hz).differentiableAt (by simp))
  have he : (chartAt F y).symm ∘ P =ᶠ[𝓝 z] e ∘ (chartAt E x).symm := by
    filter_upwards [P.open_source.mem_nhds hz] with w hw using image_eq hw
  have eq : ∀ f g : E → Y, f =ᶠ[𝓝 z] g →
      ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f z u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f z v⟫ =
      ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g z u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g z v⟫ := by
    intro f g h
    rw [h.mfderiv_eq,h.eq_of_nhds]
  have hi := eq _ _ he
  have hi' := ((isometry_smooth (E := E) (F := F) e) ((chartAt E x).symm z)).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hY hP, mfderiv_comp z hi' hX,mfderiv_eq_fderiv] at hi
  exact hi.trans (differential E F e ((chartAt E x).symm z) _ _)

lemma left_inverse (hz : z ∈ (transition E F e x y).source) :
    Function.LeftInverse
      (fderiv ℝ (transition F E e.symm y x) (transition E F e x y z))
      (fderiv ℝ (transition E F e x y) z) := by
  let P := transition E F e x y
  have h := (((regular (inverse_in hz)).differentiableAt (by simp)).hasFDerivAt.comp z
    ((regular hz).differentiableAt (by simp)).hasFDerivAt)
  have he : id =ᶠ[𝓝 z] (transition F E e.symm y x) ∘ P := by
    filter_upwards [P.open_source.mem_nhds hz] with t ht using (P.left_inv ht).symm
  intro u
  exact DFunLike.congr_fun ((h.congr_of_eventuallyEq he).unique (hasFDerivAt_id _)) u

lemma bijective (hz : z ∈ (transition E F e x y).source) :
    Function.Bijective (fderiv ℝ (transition E F e x y) z) := by
  have h := left_inverse (inverse_in hz)
  have hi : transition F E e.symm y x (transition E F e x y z) = z :=
    (transition E F e x y).left_inv hz
  rw [hi] at h
  exact ⟨(left_inverse hz).injective,h.surjective⟩

end Change

end
end PolarHeat.Riemann
