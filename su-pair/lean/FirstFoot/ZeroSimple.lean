/-
Every real zero on the other ray is simple and occurs in the labeled array.
-/
import FirstFoot.ZeroRoots

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {T y : ℝ} {m r σ : ℕ} {X : ℤ → ℝ}

namespace Roots

variable {ht : 0 < T} (h : Roots m r σ y ht X)

include h

theorem detects (x : ℝ) :
    (bank m (σ+1) y r).eval T x = 0 ↔ ∃ i : ℤ, X i = x := by
  rw [← shifted_zero m r σ ht]
  obtain ⟨a,ha,he⟩ := h.product
  let hx : Tails X := h.row.summable_odds ht
  rw [he,series_scale,mul_eq_zero,or_iff_right (Complex.ofReal_ne_zero.mpr ha)]
  constructor
  · intro hh
    obtain ⟨i,j,hij⟩ := no_other hx h.row.strict 0 hh
    exact ⟨i,by simpa [Sampling.turn] using (congrArg Complex.re hij).symm⟩
  rintro ⟨i,rfl⟩
  exact vanishes _ _ _

theorem simple (i : ℤ) : (bank m (σ+1) y r).slope T (X i) ≠ 0 := by
  let f := bank m (σ+1) y r
  let hx : Tails X := h.row.summable_odds ht
  obtain ⟨b,hb,he⟩ := h.product
  have hu : Jets.Expansion hx (r*y) π (f.wr.P T) := by
    refine ⟨-b,neg_ne_zero.mpr hb,fun x => ?_⟩
    change (bank m (σ+1) y r).eval T x = _
    unfold raw at he
    rw [coefficient_value m r (σ+1) ht 0,coefficient_flip,he,twist_scalar,← neg_smul,
      value_scale,Wronskians.value,series_twist]
    change _ * (_ * (canon hx 0 (pt x π)).re) = _
    ring
  exact ((hu.root (f.wr.horizontal _ ht) i).invariants h.row.strict).2

theorem ordinary (x : ℝ) : (bank m σ y r).eval T x ≠ 0 := by
  intro hh
  have hi := h.radial_value x
  rw [raw_real,hh,mul_zero] at hi
  exact mul_ne_zero h.nonzero (radial_pos _ _ _).ne' hi.symm

end Roots

theorem nearest {f : ℝ → ℝ} (hf : Continuous f) (hn : ∃ x, f x = 0) (x : ℝ) :
    ∃ u : ℝ, f u = 0 ∧ ∀ v, f v = 0 → |u-x| ≤ |v-x| := by
  let S := {z : ℝ | f z = 0}
  have hc : IsClosed S := isClosed_eq hf continuous_const
  obtain ⟨u,hu,he⟩ := hc.exists_infDist_eq_dist hn x
  refine ⟨u,hu,fun v hv => ?_⟩
  have hh := Metric.infDist_le_dist_of_mem (x := x) (y := v) (s := S) hv
  rwa [he,dist_comm x u,dist_comm x v,Real.dist_eq,Real.dist_eq] at hh

end ThetaRows

end
end HeatKernel.FirstFoot
