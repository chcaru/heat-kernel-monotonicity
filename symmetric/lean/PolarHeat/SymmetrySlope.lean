/-
A point symmetry negates coordinate slopes and has a uniformly isolated center locally.
-/
import PolarHeat.DistanceDetection
import PolarHeat.IsometryOverlap
import PolarHeat.SymmetricManifold

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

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


namespace Reflection

open Change Join
variable {e : X ≃ᵢ X} {a b : X}

lemma reverses (h : AtPoint E a e) (ha : a ∈ (chartAt E x).source) (u : E) :
    fderiv ℝ (transition E E e x x) (chartAt E x a) u = -u := by
  let C := chartAt E x
  let z := C a
  let P := transition E E e x x
  have hz : z ∈ P.source := by
    rw [in_overlap]
    change z ∈ C.target ∧ e (C.symm (C a)) ∈ C.source
    rw [C.left_inv ha,h.1]
    exact ⟨C.map_source ha,ha⟩
  have inv : C.symm z = a := C.left_inv ha
  have cent : P z = z := by
    change C (e (C.symm z)) = z
    rw [inv,h.1]
  have he : C.symm ∘ P =ᶠ[𝓝 z] e ∘ C.symm := by
    filter_upwards [P.open_source.mem_nhds hz] with w hw using image_eq hw
  have hc : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) C.symm z :=
    (contMDiffOn_chart_symm (n := ∞) |>.contMDiffAt
      (C.open_target.mem_nhds (C.map_source ha))).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) P z :=
    mdifferentiableAt_iff_differentiableAt.mpr ((regular hz).differentiableAt (by simp))
  have hd := he.mfderiv_eq («I» := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  have hf := (h.2.2.1 (C.symm z)).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) C.symm (P z) := cent.symm ▸ hc
  rw [mfderiv_comp z ht hp,mfderiv_comp z hf hc,cent,inv,mfderiv_eq_fderiv] at hd
  apply lift_inj (C.map_source ha)
  have hi := DFunLike.congr_fun hd u
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.symm z
  exact hi.trans ((h.2.2.2 (D u)).trans (map_neg D u).symm)

lemma neg_slope (h : AtPoint E a e) (ha : a ∈ (chartAt E x).source)
    (hb : DifferentiableAt ℝ (obs x b) (chartAt E x a)) :
    fderiv ℝ (obs x (e b)) (chartAt E x a) = -fderiv ℝ (obs x b) (chartAt E x a) := by
  let C := chartAt E x
  let z := C a
  let P := transition E E e x x
  have hz : z ∈ P.source := by
    rw [in_overlap]
    change z ∈ C.target ∧ e (C.symm (C a)) ∈ C.source
    rw [C.left_inv ha,h.1]
    exact ⟨C.map_source ha,ha⟩
  have cent : P z = z := by
    change C (e (C.symm (C a))) = z
    rw [C.left_inv ha,h.1]
  have he : obs x (e b) =ᶠ[𝓝 z] (obs x b) ∘ P := by
    filter_upwards [P.open_source.mem_nhds hz] with w hw
    dsimp only [Function.comp_apply,obs,P]
    rw [image_eq hw,← e.dist_eq (e _) b,h.2.1]
  have hd : DifferentiableAt ℝ (obs x b) (P z) := by rw [cent]; exact hb
  rw [he.fderiv_eq,fderiv_comp z hd ((regular hz).differentiableAt (by simp)),cent]
  ext w
  exact (congrArg (fderiv ℝ (obs x b) z) (reverses h ha w)).trans (map_neg _ _)

lemma isolate {V : Set X} (hd : Detect (chartAt E x).symm (chartAt E x) V)
    (ha : a ∈ V) (hb : b ∈ V) (hc : a ∈ (chartAt E x).source)
    (h : AtPoint E a e) (he : e b = b) : b = a := by
  have aux (y : X) (hy : y ∈ V) (hf : e y = y) :
      fderiv ℝ (obs x y) (chartAt E x a) = 0 := by
    have hh := neg_slope h hc (b := y) (hd.diff _ ha _ hy)
    rw [hf] at hh
    ext w
    have hw := DFunLike.congr_fun hh w
    rw [_root_.neg_apply] at hw
    exact (show fderiv ℝ (obs x y) (chartAt E x a) w = 0 by linarith)
  exact hd.inj a ha hb ha ((aux b hb he).trans (aux a ha h.1).symm)

end Reflection

end
end PolarHeat.Riemann
