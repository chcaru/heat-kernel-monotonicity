/-
Integrate the third-derivative bounds from the endpoint. Both sides of
the resulting strips are polynomials with rational coefficients.
-/
import SU4.Rows
import Mathlib.Analysis.Convex.Deriv

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


lemma compare_left {f g f' g' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (ht : f 1 < g 1) (hd : ∀ x ≤ 1, g' x ≤ f' x) {s : ℝ} (hs : s ≤ 1) :
    f s < g s := by
  have h (x : ℝ) : HasDerivAt (fun y => f y - g y) (f' x - g' x) x :=
    (hf x).sub (hg x)
  have hc : Continuous (fun y => f y - g y) :=
    continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have hm : MonotoneOn (fun y => f y - g y) (Set.Iic 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => f' x - g' x)
      (convex_Iic _) hc.continuousOn (fun x _ => (h x).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (hd x (Set.mem_Iic.mp (interior_subset hx))))
  exact sub_neg.mp ((hm (Set.mem_Iic.mpr hs) (Set.mem_Iic.mpr le_rfl) hs).trans_lt (sub_neg.mpr ht))

def U (p : ℕ) (B : Block) (s : ℝ) := q^p * B (rate s)
def V (p : ℕ) (B : Block) (s : ℝ) := q^p * B (accel s)
def tangent (b d s : ℝ) := b/10^6 - d/1000*(1-s)
def quadratic (a b d s : ℝ) := a/10^6 - b/10^6*(1-s) + d/2000*(1-s)^2

lemma tangent_diff (b d s : ℝ) : HasDerivAt (tangent b d) (d/1000) s := by
  have h := (((hasDerivAt_id' s).const_sub 1).const_mul (d/1000)).const_sub (b/10^6)
  exact h.congr_deriv (by ring)

lemma quad_diff (a b d s : ℝ) : HasDerivAt (quadratic a b d) (tangent b d s) s := by
  have h := (hasDerivAt_id' s).const_sub 1
  have hh := ((h.const_mul (b/10^6)).const_sub (a/10^6)).add
    ((h.pow 2).const_mul (d/2000))
  exact hh.congr_deriv (by unfold tangent; ring)

namespace Row

variable {B : Block} {p : ℕ} {a b d : ℝ} (R : Row B p a b d)

include R

theorem du (s : ℝ) : HasDerivAt (U p B) (V p B s) s :=
  (R.laws.diff (f := rate) (rate_diff s)).const_mul _

theorem dv (s : ℝ) : HasDerivAt (V p B) (q^p * B (jerk s)) s :=
  (R.laws.diff (f := accel) (accel_diff s)).const_mul _

theorem v_lo {s : ℝ} (hs : s ≤ 1) : tangent b d s < V p B s := by
  refine compare_left (tangent_diff b d) R.dv ?_ ?_ hs
  · simpa [V,tangent] using R.c.1
  · exact fun x _ => (abs_lt.mp (R.j x)).2.le

theorem v_hi {s : ℝ} (hs : s ≤ 1) : V p B s < tangent (b+1) (-d) s := by
  refine compare_left R.dv (tangent_diff (b+1) (-d)) ?_ ?_ hs
  · simpa [V,tangent] using R.c.2
  · exact fun x _ => by linarith [(abs_lt.mp (R.j x)).1]

theorem u_lo {s : ℝ} (hs : s ≤ 1) : quadratic a (b+1) (-d) s < U p B s := by
  refine compare_left (quad_diff a (b+1) (-d)) R.du ?_ ?_ hs
  · simpa [U,quadratic] using R.r.1
  · exact fun _ hx => (R.v_hi hx).le

theorem u_hi {s : ℝ} (hs : s ≤ 1) : U p B s < quadratic (a+1) b d s := by
  refine compare_left R.du (quad_diff (a+1) b d) ?_ ?_ hs
  · simpa [U,quadratic] using R.r.2
  · exact fun _ hx => (R.v_lo hx).le

end Row

end
end HeatKernel.FirstFoot.Witness
