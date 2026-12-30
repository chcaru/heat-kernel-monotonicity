/-
Every interior frequency has strictly smaller norm and spectral energy.
-/
import PolarHeat.StringDominance

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

theorem string_strict (p : CentralForm R L) (w : Weyl R) (i : ι)
    (hj : n < steps (R i).a v) :
    ‖step (R i).a v n‖^2 < ‖v‖^2 ∧ energy R (step (R i).a v n) < energy R v := by
  let a := (R i).a
  let d := (n:ℝ) + 1
  have hd : 0 < d := by unfold d; positivity
  have ht : d < height a v := inside_height hj
  have hh : 0 < height a v := hd.trans ht
  have hv : ‖step a v n‖^2 < ‖v‖^2 := by
    have ha : 0 < ‖a‖^2 := pow_pos (norm_pos_iff.mpr (p.nonzero i)) _
    rw [height_eq,lt_div_iff₀ ha] at ht
    change ‖v - d • a‖^2 < _
    rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hd.le,mul_pow,real_inner_smul_right]
    nlinarith only [mul_lt_mul_of_pos_left ht hd]
  refine ⟨hv,?_⟩
  let t := d / height a v
  have h : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos hd hh).le,(div_lt_one hh).mpr ht |>.le⟩
  have he : (1-t) • v + t • reflect a v = step a v n := by
    rw [reflect_eq,smul_sub,smul_smul,show t * height a v = d from div_mul_cancel₀ d hh.ne']
    change _ = v - d • a
    module
  have hc := linear_convex R v (reflect a v) h
  rw [he,linear_invariant w] at hc
  change energy R (step a v n) < energy R v
  rw [split_energy,split_energy]
  linarith

end
end PolarHeat.Harmonic
