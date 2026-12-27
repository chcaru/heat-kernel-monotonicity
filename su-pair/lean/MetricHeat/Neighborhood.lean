/-
Choose neighborhoods for the exponential chart. The inverse of the
ambient exponential is analytic at the identity, so it is smooth on
a neighborhood. Keep the metric positive on the same charts.
-/
import MetricHeat.Metric
import Mathlib.Geometry.Manifold.IsManifold.Basic

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

variable {d : ℕ} {B : Fin d → Mat n}

theorem log_analytic : ContDiffAt ℝ ω (logarithm : Mat n → Mat n) 1 := by
  have hf : ContDiffAt ℝ ω NormedSpace.exp (0 : Mat n) :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt
  have h := hf.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ (Mat n))
    hasFDerivAt_exp_zero (by simp)
  rw [NormedSpace.exp_zero] at h
  exact h

theorem coord_analytic (B : Fin d → Mat n) (g : SU n) :
    ContDiffAt ℝ ω (localCoord B g) g.val := by
  have h : ContDiffAt ℝ ω logarithm (star g.val * g.val) := by
    rw [left_unit]
    exact log_analytic
  exact (readOff B).contDiff.contDiffAt.comp _ (h.comp _ (contDiffAt_const.mul contDiffAt_id))

def Axes.nearBase (h : Axes B) (g : SU n) : Set (SU n) :=
  interior {y : SU n | h.patch g (localCoord B g y.val) = y ∧
    ContDiffAt ℝ ∞ (localCoord B g) y.val}

def Axes.nearOrigin (h : Axes B) (g : SU n) : Set (Params d) :=
  interior {x : Params d | localCoord B g (h.patch g x).val = x ∧
    0 < (h.metric g x).det}

theorem Axes.base_mem (h : Axes B) (g : SU n) : g ∈ h.nearBase g := by
  apply mem_interior_iff_mem_nhds.mpr
  have ht : Tendsto (fun y : SU n => y.val) (𝓝 g) (𝓝 g.val) :=
    continuous_subtype_val.continuousAt.tendsto
  filter_upwards [h.write_coord g,ht.eventually ((coord_analytic B g).eventually (by simp))]
    with y he hd
  exact ⟨he,hd.of_le le_top⟩

theorem Axes.origin_mem (h : Axes B) (g : SU n) : 0 ∈ h.nearOrigin g :=
  mem_interior_iff_mem_nhds.mpr ((h.read_patch g).and (h.det_positive g))

theorem Axes.nearBase_spec (h : Axes B) (g : SU n) {y : SU n} (hy : y ∈ h.nearBase g) :
    h.patch g (localCoord B g y.val) = y ∧ ContDiffAt ℝ ∞ (localCoord B g) y.val :=
  by
    unfold Axes.nearBase at hy
    have hs := interior_subset hy
    exact hs

theorem Axes.nearOrigin_spec (h : Axes B) (g : SU n) {x : Params d} (hx : x ∈ h.nearOrigin g) :
    localCoord B g (h.patch g x).val = x ∧ 0 < (h.metric g x).det :=
  by
    unfold Axes.nearOrigin at hx
    have hs := interior_subset hx
    exact hs

theorem Axes.coord_continuous (h : Axes B) (g : SU n) :
    ContinuousOn (fun y : SU n => localCoord B g y.val) (h.nearBase g) := by
  intro y hy
  exact ((h.nearBase_spec g hy).2.continuousAt.comp
    continuous_subtype_val.continuousAt).continuousWithinAt

def Axes.coordChart (h : Axes B) (g : SU n) : OpenPartialHomeomorph (SU n) (Params d) where
  toFun y := localCoord B g y.val
  invFun := h.patch g
  source := h.nearBase g ∩ (fun y : SU n => localCoord B g y.val) ⁻¹' h.nearOrigin g
  target := h.nearOrigin g ∩ h.patch g ⁻¹' h.nearBase g
  map_source' := by
    intro y hy
    refine ⟨hy.2,?_⟩
    change h.patch g (localCoord B g y.val) ∈ h.nearBase g
    rw [(h.nearBase_spec g hy.1).1]
    exact hy.1
  map_target' := by
    intro x hx
    refine ⟨hx.2,?_⟩
    change localCoord B g (h.patch g x).val ∈ h.nearOrigin g
    rw [(h.nearOrigin_spec g hx.1).1]
    exact hx.1
  left_inv' := fun _ hy => (h.nearBase_spec g hy.1).1
  right_inv' := fun _ hx => (h.nearOrigin_spec g hx.1).1
  continuousOn_toFun := (h.coord_continuous g).mono Set.inter_subset_left
  continuousOn_invFun := (h.patch_continuous g).continuousOn
  open_source := (h.coord_continuous g).isOpen_inter_preimage isOpen_interior isOpen_interior
  open_target := isOpen_interior.inter (isOpen_interior.preimage (h.patch_continuous g))

theorem Axes.center_mem (h : Axes B) (g : SU n) : g ∈ (h.coordChart g).source := by
  refine ⟨h.base_mem g,?_⟩
  change localCoord B g g.val ∈ h.nearOrigin g
  rw [localCoord_center]
  exact h.origin_mem g

end
end HeatKernel.FirstFoot.MetricHeat
