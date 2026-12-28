/-
The bridge bound for the logarithmic time derivative on the full closed SU alcove.
-/
import ClassicalGroups.BridgeInequality

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


open ShortTime

def signal (b : Fin n) (x : Vec n) (t : ℝ) :=
  log (Weyl.density t (Weyl.groupPoint b x)) - (scale0 n + dimHalf n * log (π^2/t) +
    rho n/(π^2/t)) + π^2/t*sq x

theorem scale_pos (b : Fin n) (ht : 0 < t) (x : Vec n) : 0 < scaledValue b t x :=
  mul_pos (Turns.scale_pos (Fin.pos b) ht)
    (MatrixHeat.density_pos (Fin.pos b) (flip_pos ht) _)

theorem signal_eq (b : Fin n) (ht : 0 < t) (x : Vec n) :
    signal b x t = log (scaledValue b (π^2/t) x) -
      log (ShortTime.factorials n / Lattice.constant n) + π^2/t*sq x := by
  have hn := Fin.pos b
  have hp := flip_pos ht
  have hf := div_pos (ShortTime.factorials_pos n) (Lattice.constant_pos n)
  have hl := Turns.scale_pos hn hp
  rw [signal,← common_log hn hp,scaledValue,value,ShortTime.flip_flip,common,log_div hf.ne' hl.ne',
    log_mul hl.ne' (MatrixHeat.density_pos hn ht _).ne']
  ring

theorem signal_anti (b : Fin n) (h : Alcove x) (ht : 0 < t) (hu : t ≤ T) :
    signal b x T ≤ signal b x t := by
  have hT := ht.trans_le hu
  have he := on_closure b (flip_pos hT) (show π^2/T ≤ π^2/t by gcongr) h
  have hl := log_le_log (scale_pos b (flip_pos hT) x) he
  rw [log_mul (exp_pos _).ne' (scale_pos b (flip_pos ht) x).ne',log_exp] at hl
  rw [signal_eq b ht,signal_eq b hT];linarith

theorem scale_deriv (n : ℕ) (ht : 0 < t) :
    HasDerivAt (fun u => scale0 n + dimHalf n * log (π^2/u) + rho n/(π^2/u))
      (-(dimHalf n)/t + n*((n:ℝ)^2-1)/12) t := by
  have hm := invert ht
  refine ((((hm.log (flip_pos ht).ne').const_mul (dimHalf n)).const_add (scale0 n)).fun_add
    ((hasDerivAt_const t (rho n)).div hm (flip_pos ht).ne')).congr_deriv ?_
  rw [rho];field_simp;ring

theorem bound_slope (b : Fin n) (h : Alcove x) (ht : 0 < t) :
    deriv (fun s => Weyl.density s (Weyl.groupPoint b x)) t / Weyl.density t (Weyl.groupPoint b x)
      ≤ n*((n:ℝ)^2-1)/12 - ((n:ℝ)^2-1)/(2*t) + π^2*sq x/t^2 := by
  have hn := Fin.pos b
  have he := (MatrixHeat.equation hn (Geometric.canonical_frame b)).heat t ht (Weyl.groupPoint b x)
  have hd := (((he.differentiableAt.hasDerivAt.log (MatrixHeat.density_pos hn ht _).ne').fun_sub
    (scale_deriv n ht)).fun_add ((invert ht).mul_const (sq x)))
  have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hu : ∀ᶠ s in 𝓝[>] t, slope (signal b x) t s ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (signal_anti b h ht (le_of_lt hs)))
      (sub_nonneg.mpr (le_of_lt hs))
  have hl := le_of_tendsto hh hu
  rw [dimHalf] at hl
  simp only [div_eq_mul_inv,mul_inv,← inv_pow] at hl ⊢
  linarith only [hl]
end
end HeatKernel.FirstFoot.Bridge
