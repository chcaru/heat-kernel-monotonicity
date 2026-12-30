/-
Maximal flats as maximal images of locally distance-preserving Euclidean maps.
-/
import PolarHeat.SymmetricManifold
import PolarHeat.OrbitRays

open Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

namespace Riemann
variable {X V : Type} [MetricSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → X} {x : X} {S : Set X}

/-- The Euclidean parametrization preserves distances locally at every point.
It may wrap around and need not be injective. -/
def FlatMap (f : V → X) : Prop :=
  ∀ v, ∃ r > (0:ℝ), ∀ u ∈ ball v r, ∀ w ∈ ball v r, dist (f u) (f w) = ‖u-w‖

/-- The image of a complete totally geodesic Euclidean immersion, in metric terms. -/
def FlatImage (S : Set X) : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
    (_ : FiniteDimensional ℝ W) (f : W → X), FlatMap f ∧ range f = S

def MaximalFlat (S : Set X) : Prop :=
  FlatImage S ∧ ∀ U, FlatImage U → S ⊆ U → U ⊆ S

omit [InnerProductSpace ℝ V] in
lemma FlatMap.shift (h : FlatMap f) (a : V) : FlatMap (fun v => f (v+a)) := by
  intro v
  obtain ⟨r,hr,hh⟩ := h (v+a)
  refine ⟨r,hr,fun u hu w hw => ?_⟩
  rw [hh (u+a) (by simpa [mem_ball] using hu) (w+a) (by simpa [mem_ball] using hw),
    add_sub_add_right_eq_sub]

lemma FlatImage.at_point (h : FlatImage S) (hx : x ∈ S) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (f : W → X), FlatMap f ∧ f 0 = x ∧ range f = S := by
  obtain ⟨W,_,_,_,f,hf,rfl⟩ := h
  obtain ⟨a,rfl⟩ := hx
  refine ⟨W,inferInstance,inferInstance,inferInstance,_,hf.shift a,by simp,?_⟩
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w+a,rfl⟩
  rintro ⟨w,rfl⟩
  exact ⟨w-a,by simp⟩

lemma FlatMap.ray (h : FlatMap f) (v : V) :
    Geodesic ‖v‖ (fun t : ℝ => f (t • v)) := by
  intro t
  obtain ⟨r,hr,hi⟩ := h (t • v)
  have hc : Continuous (fun s : ℝ => s • v) := by fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr) (x := t))
  refine ⟨δ,hδ,fun s hs u hu => ?_⟩
  rw [hi _ (hd hs) _ (hd hu),← sub_smul,norm_smul,Real.norm_eq_abs]

end Riemann
end
end PolarHeat
