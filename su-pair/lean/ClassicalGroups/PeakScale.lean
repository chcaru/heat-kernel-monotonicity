/-
The rescaled location of the peak and its consequences for each fixed Taylor index.
-/
import ClassicalGroups.HeadModel

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


open Classical in
def selected (m : ℕ) := if h : Large (m+1) then h.peak.choose else 1

theorem at_peak : ∀ᶠ m : ℕ in atTop, Peak (m+1) (selected m) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually large] with m h
  rw [selected,dif_pos h]
  exact h.peak.choose_spec

theorem selected_pos (m : ℕ) : 0 < selected m := by
  rw [selected]
  split
  next h => exact h.peak.choose_spec.pos
  exact one_pos

theorem degrees (q : ℕ) : Tendsto (fun m : ℕ => (↑(m+q:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat q)

theorem selected_grows : Tendsto selected atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [at_peak] with m h
  have he := h.low
  push_cast at he
  change (m:ℝ) ≤ selected m
  nlinarith [sq_nonneg ((m:ℝ)-1)]

def gamma (m : ℕ) := 2*selected m/↑(m+1:ℕ)^2

theorem scale_limit : Tendsto gamma atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) ?_
    (tendsto_const_nhds (x := (80:ℝ)) |>.div_atTop (degrees 1))
  filter_upwards [at_peak] with m h
  have he : gamma m - 1 = 2*offset (m+1) (selected m)/↑(m+1:ℕ)^2 := by
    unfold gamma offset
    field_simp
  rw [Real.norm_eq_abs,he,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2),
    abs_of_pos (by positivity : (0:ℝ) < (↑(m+1:ℕ):ℝ)^2)]
  have hp := h.spread
  field_simp
  linarith


theorem ratio_limit (q : ℕ) :
    Tendsto (fun m : ℕ => (↑(m+q:ℕ):ℝ)/↑(m+1:ℕ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (q:ℝ)-1)).div_atTop (degrees 1)
  rw [← add_zero (1:ℝ)]
  refine (tendsto_const_nhds.add h).congr' (Eventually.of_forall fun m => ?_)
  push_cast
  field_simp
  ring

theorem argument_limit (q : ℕ) :
    Tendsto (fun m : ℕ => (↑(m+q:ℕ):ℝ)^2/(-2*selected m)) atTop (𝓝 (-1)) := by
  have h := ((ratio_limit q).pow 2).neg.div scale_limit one_ne_zero
  rw [one_pow,div_one] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  dsimp [gamma]
  have := selected_pos m
  field_simp

theorem core_limit {q : ℕ} (hq : 0 < q) :
    Tendsto (fun m : ℕ => core m (selected m) (m+q)) atTop (𝓝 (exp (-1))) := by
  have he : Tendsto (fun m : ℕ => exp (-selected m/4)) atTop (𝓝 0) := by
    simp_rw [neg_div,div_eq_mul_inv]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (selected_grows.atTop_mul_const (by positivity))
  have hh := ((((tendsto_const_nhds (x := (q:ℝ)+1)).div_atTop (degrees q)).mul_const
    16).mul_const (exp 64)).add he
  rw [zero_mul,zero_mul,zero_add] at hh
  have hx : Tendsto (fun m => exp ((↑(m+q:ℕ):ℝ)^2/(-2*selected m)) -
      core m (selected m) (m+q)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [at_peak,eventually_ge_atTop q] with m h hm
    have ha := core_asymptotic h (by omega : m < m+q) (by omega)
    simpa only [Nat.cast_add,add_sub_cancel_left] using ha
  simpa using ((argument_limit q).rexp.sub hx)
end
end HeatKernel.FirstFoot.EdgeJets
