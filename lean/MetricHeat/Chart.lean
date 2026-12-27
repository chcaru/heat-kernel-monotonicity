/-
Centered exponential coordinates. Explicit neighborhood inverses are
proved in the subspace topology of the special unitary group. The
coordinate map also has a smooth extension off the group.
-/
import MetricHeat.Coefficients
import MetricHeat.Logarithm

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

variable {d : ℕ} {B : Fin d → Mat n}

def Axes.patch (h : Axes B) (g : SU n) (x : Params d) : SU n :=
  g * ⟨NormedSpace.exp (mix B x),by
    simpa only [one_smul] using (h.mix_tangent x).path 1⟩

def localCoord (B : Fin d → Mat n) (g : SU n) (M : Mat n) : Params d :=
  readOff B (logarithm (star g.val * M))

theorem Axes.patch_val (h : Axes B) (g : SU n) (x : Params d) :
    (h.patch g x).val = g.val * NormedSpace.exp (mix B x) := rfl

theorem Axes.patch_zero (h : Axes B) (g : SU n) : h.patch g 0 = g := by
  apply Subtype.ext
  rw [h.patch_val,map_zero,NormedSpace.exp_zero,mul_one]

theorem Axes.patch_line (h : Axes B) (g : SU n) (i : Fin d) (s : ℝ) :
    h.patch g (s • direction i) = g * ray (B i) (h.tangent i).path s := by
  apply Subtype.ext
  rw [h.patch_val,map_smul,mix_direction]
  rfl

theorem Axes.patch_smooth (h : Axes B) (g : SU n) :
    ContDiff ℝ ∞ (fun x => (h.patch g x).val) :=
  contDiff_const.mul (exp_smooth.comp (mix B).contDiff)

theorem Axes.patch_continuous (h : Axes B) (g : SU n) : Continuous (h.patch g) :=
  continuous_induced_rng.mpr (h.patch_smooth g).continuous

theorem left_unit (g : SU n) : star g.val * g.val = 1 :=
  (mem_specialUnitaryGroup_iff.mp g.property).1.1

theorem right_unit (g : SU n) : g.val * star g.val = 1 :=
  (mem_specialUnitaryGroup_iff.mp g.property).1.2

theorem localCoord_center (B : Fin d → Mat n) (g : SU n) : localCoord B g g.val = 0 := by
  rw [localCoord,left_unit,log_one,map_zero]

theorem localCoord_smooth (B : Fin d → Mat n) (g : SU n) :
    ContDiffAt ℝ ∞ (localCoord B g) g.val := by
  have h : ContDiffAt ℝ ∞ logarithm (star g.val * g.val) := by
    rw [left_unit]
    exact log_smooth
  exact (readOff B).contDiff.contDiffAt.comp _ (h.comp _ (contDiffAt_const.mul contDiffAt_id))

theorem Axes.read_patch (h : Axes B) (g : SU n) :
    ∀ᶠ x in 𝓝 (0 : Params d), localCoord B g (h.patch g x).val = x := by
  have h0 : Tendsto (mix B) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using ((mix B).continuous.continuousAt (x := 0)).tendsto
  filter_upwards [h0.eventually log_near_zero] with x hx
  rw [localCoord,h.patch_val,← mul_assoc,left_unit,one_mul,hx,h.readOff_mix]

theorem Axes.write_coord (h : Axes B) (g : SU n) :
    ∀ᶠ y in 𝓝 g, h.patch g (localCoord B g y.val) = y := by
  let f := fun y : SU n => star g.val * y.val
  have hf : Continuous f := continuous_const.mul continuous_subtype_val
  have ht : Tendsto f (𝓝 g) (𝓝 1) := by
    simpa only [f,left_unit] using (hf.continuousAt (x := g)).tendsto
  filter_upwards [ht.eventually log_tangent,ht.eventually exp_near_one] with y hy hy'
  have hg : f y ∈ specialUnitaryGroup (Fin n) ℂ := (g⁻¹*y).property
  apply Subtype.ext
  rw [h.patch_val,localCoord,h.mix_readOff (hy hg),hy']
  exact (mul_assoc g.val (star g.val) y.val).symm.trans (by rw [right_unit,one_mul])

end
end HeatKernel.FirstFoot.MetricHeat
