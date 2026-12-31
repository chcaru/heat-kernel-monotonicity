/-
The cancelled heat residual extends to zero as a continuous function with values in C(X).
-/
import PolarHeat.PositiveTrialGerm

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
include b

omit b in
def defect (G : E → E → Form E) (F : E → E → X) (r : ℝ) (χ : E → ℝ) (n : ℕ)
    (a : E) (t : ℝ) : C(X,ℝ) :=
  Vary.pack (fun s y => if 0 < s then force G F r χ n a s y else 0) t

lemma slab_defect (hn : 0 < -halfDim E + n) (ha : a ∈ S) (u : Set.Icc (0:ℝ) t) :
    defect G F r χ n a u.val = (Vary.pack (slab G F r χ n t) a).curry u := by
  have e := Vary.pack_eq (fun y => b.slab_regular (m:=0) (by simpa using hn) (t:=t) ha y)
  let g := (Vary.pack (slab G F r χ n t) a).curry u
  have he : (fun y => if 0 < u.val then force G F r χ n a u.val y else 0) = ⇑g := by
    funext y
    exact (congrFun e (u,y)).symm
  have hc := g.continuous
  rw [← he] at hc
  unfold defect Vary.pack
  rw [dif_pos hc]
  exact ContinuousMap.ext (congrFun he)

theorem defect_continuous (hn : 0 < -halfDim E + n) (ha : a ∈ S) :
    ContinuousOn (defect G F r χ n a) (Set.Ici 0) := by
  apply continuousOn_of_locally_continuousOn
  intro u _
  refine ⟨Set.Iio (u+1),isOpen_Iio,lt_add_one u,?_⟩
  have e : ContinuousOn (defect G F r χ n a) (Set.Icc 0 (u+1)) := by
    rw [continuousOn_iff_continuous_restrict]
    exact (Vary.pack (slab G F r χ n (u+1)) a).curry.continuous.congr
      (fun v => (b.slab_defect hn ha v).symm)
  exact e.mono fun _ h => ⟨h.1,le_of_lt h.2⟩

end Patch
end Moving
end
end PolarHeat.Riemann
