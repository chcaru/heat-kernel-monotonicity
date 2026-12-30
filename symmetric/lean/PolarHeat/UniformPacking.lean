/-
Bundle locally continuous slices and identify the derivative in uniform norm.
-/
import PolarHeat.ParameterGerm

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Vary

variable {G X : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace X]
    {s : Set E} {f : E → X → F} {x : E} {y : X} {m : ℕ}

open scoped Classical

def pack (f : E → X → F) (x : E) : C(X,F) :=
  if h : Continuous (f x) then ⟨f x,h⟩ else 0

lemma pack_eq (h : ∀ y, Regular G m f x y) : ⇑(pack f x) = f x := by
  have hc : Continuous (f x) := continuous_iff_continuousAt.mpr fun y =>
    (h y).cont.comp (f := fun z => (x,z)) (continuousAt_const.prodMk continuousAt_id)
  rw [pack,dif_pos hc]
  rfl

lemma packed (ho : IsOpen s) (h : ∀ x ∈ s, ∀ y, Regular G m f x y) :
    ContinuousOn (pack f) s := by
  refine ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_
  rintro ⟨x,y⟩ hx
  apply ContinuousAt.continuousWithinAt
  apply (h x hx.1 y).cont.congr
  filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hx.1)] with p hp
  exact (congrFun (pack_eq (h p.1 hp)) p.2).symm

variable [CompactSpace X]

theorem derivative (ho : IsOpen s) (h : ∀ x ∈ s, ∀ y, Regular G (m+1) f x y)
    (hx : x ∈ s) :
    HasFDerivAt (pack f) (Parameter.assemble (pack (vertical f) x)) x := by
  have hd := fun x hx y => (h x hx y).step.1
  apply Parameter.uniform_deriv ho (packed ho hd) _ hx
  intro z hz y
  rw [pack_eq (hd z hz)]
  apply (h z hz y).step.2.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with v hv
  exact congrFun (pack_eq (h v hv)) y
end Vary
end
end PolarHeat.Geometry
