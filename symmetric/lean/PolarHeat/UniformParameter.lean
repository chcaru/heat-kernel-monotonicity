/-
Smooth dependence in the uniform norm from jointly smooth coordinate families.
-/
import PolarHeat.CompactParameter

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Manifold
open scoped Manifold
namespace Parameter

variable {G X : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace X]
    [ChartedSpace G X] [CompactSpace X]
    {s : Set E} {f : E → C(X,F)} {x : E}

def assemble : C(X,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(X,F) :=
  (ContinuousLinearMap.compL ℝ E C(X,E) C(X,F)).flip (ContinuousLinearMap.const ℝ X) |>.comp act

set_option maxHeartbeats 500000 in
lemma uniform_deriv (ho : IsOpen s) {D : E → C(X,E →L[ℝ] F)} (hc : ContinuousOn D s)
    (hd : ∀ x ∈ s, ∀ y, HasFDerivAt (fun z => f z y) (D x y) x)
    (hx : x ∈ s) : HasFDerivAt f (assemble (D x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx)
    ((hc.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds (ball_mem_nhds (D x) hε)))
  filter_upwards [ball_mem_nhds x hδ] with w hw
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (w-x)))).mpr
  intro y
  let k := fun z => f z y
  have hi (z) (hz : z ∈ ball x δ) : DifferentiableAt ℝ k z :=
    (hd z (hb hz).1 y).differentiableAt
  have ht (z) (hz : z ∈ ball x δ) :
      ‖fderiv ℝ k z - D x y‖ ≤ ε := by
    dsimp only [k]
    rw [(hd z (hb hz).1 y).fderiv]
    have h : dist (D z) (D x) < ε := (hb hz).2
    rw [dist_eq_norm (D z) (D x)] at h
    exact ((D z - D x).norm_coe_le_norm y).trans h.le
  exact (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le'
    hi ht (mem_ball_self hδ) hw

lemma post_linear {B Z : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : E → B} {n : ℕ}
    (A : B →L[ℝ] Z) (h : ContDiffOn ℝ n g s) : ContDiffOn ℝ n (A ∘ g) s :=
  A.contDiff.comp_contDiffOn h

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
theorem Smooth.smooth (ho : IsOpen s) (h : Smooth G f s) : ContDiffOn ℝ ∞ f s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero => simpa using h.cont
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    obtain ⟨D,hD,hd⟩ := partial_exists ho h
    have he {x} (hx : x ∈ s) := uniform_deriv ho hD.cont hd hx
    refine ⟨fun x hx => (he hx).differentiableAt.differentiableWithinAt,fun h => by simp at h,?_⟩
    let A : C(X,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(X,F) := assemble
    have ht := post_linear (B := C(X,E →L[ℝ] F)) (Z := E →L[ℝ] C(X,F))
      (g := D) (n := n) A (ih hD)
    exact ht.congr fun x hx => (he hx).fderiv

end Parameter
end
end PolarHeat.Geometry
