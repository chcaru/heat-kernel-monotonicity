/-
Second-order remainders with joint value and derivative bounds in the open cell.
-/
import PolarHeat.InteriorCoefficients

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace InteriorAt
variable (a : InteriorAt R x G)

def remainder (t : ℝ) (y : V) :=
  a.poly.rest t y - scaled (exponent R) a.package.V t y / t^2

lemma decompose (ht : 0 < t) (z : V) :
    a.package.profile t z = a.F 0 z + t * a.poly.linear z + t^2 * a.remainder t z := by
  simp only [remainder,ExpansionAt.profile,Pi.sub_apply]
  rw [a.poly.formula t z,mul_sub,mul_div_cancel₀ _ (pow_ne_zero 2 ht.ne')]
  ring

lemma smooth_zero : ContDiff ℝ ∞ (a.F 0) :=
  a.package.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma continuous_remainder (ht : 0 < t) : ContDiff ℝ 2 (a.remainder t) :=
  ((a.poly.tail.comp (f := fun z => (t,z)) (contDiff_const.prodMk contDiff_id)).of_le
    (by decide)).sub ((a.package.error.scaled_twice ht).div_const _)

lemma tail_value :
    Tendsto (Function.uncurry a.remainder) (atStart x) (𝓝 (a.poly.rest 0 x)) := by
  have hu := (a.poly.tail.continuous.tendsto (0,x)).comp atStart_zero
  have hv := a.package.error.scaled_value (l := 2) a.order
  simpa only [sub_zero] using! hu.sub hv

lemma tail_gradient (v : V) :
    Tendsto (fun p => fderiv ℝ (a.remainder p.1) p.2 v) (atStart x)
      (𝓝 (fderiv ℝ (a.poly.rest 0) x v)) := by
  have hu := ((spatial_first a.poly.tail v).continuous.tendsto (0,x)).comp atStart_zero
  have hv := a.package.error.scaled_first (l := 2) a.order v
  have hh := hu.sub hv
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [atStart_pos] with p hp
  have hd := (a.package.error.scaled_twice hp).differentiable (by norm_num) p.2
  unfold remainder
  simp only [div_eq_mul_inv]
  rw [fderiv_fun_sub ((amplitude_slice a.poly.tail.contDiffAt).differentiableAt (by simp))
    (hd.mul_const _), _root_.sub_apply, fixed_mul hd (differentiableAt_const _)]
  simp [Function.uncurry,mul_comm]
end InteriorAt
end
end PolarHeat.Riemann
