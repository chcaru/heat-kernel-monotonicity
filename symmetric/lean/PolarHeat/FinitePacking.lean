/-
Finite smoothness in the uniform norm on any compact index space, including a closed time interval.
-/
import PolarHeat.UniformPacking

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Vary

variable {G X : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace X]
    {s : Set E} {f : E → X → F} {x : E} {y : X} {m : ℕ}

lemma vanish (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (m : ℕ)
    (he : ∀ᶠ q in 𝓝 (x,y), f q.1 q.2 = 0) : Regular G m f x y :=
  ⟨fun _ => 0,fun _ => 0,continuousAt_const,contDiffAt_const,he⟩

variable [CompactSpace X]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
theorem smooth (ho : IsOpen s) (h : ∀ x ∈ s, ∀ y, Regular G m f x y) :
    ContDiffOn ℝ m (pack f) s := by
  induction m generalizing F with
  | zero => simpa using packed ho h
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    have hd := fun x hx y => (h x hx y).step.1
    have he {x} (hx : x ∈ s) := derivative ho h hx
    refine ⟨fun x hx => (he hx).differentiableAt.differentiableWithinAt,fun h => by simp at h,?_⟩
    let A : C(X,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(X,F) := Parameter.assemble
    have ht := Parameter.post_linear (B := C(X,E →L[ℝ] F)) (Z := E →L[ℝ] C(X,F))
      (g := pack (vertical f)) (n := n) A (ih hd)
    exact ht.congr fun x hx => (he hx).fderiv
end Vary
end
end PolarHeat.Geometry
