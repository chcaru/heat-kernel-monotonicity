/-
Absolute convergence of the double series and recovery of the Taylor coefficients of the physical kernel.
-/
import ClassicalGroups.FreeDegree

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


abbrev Slice (m : ℕ) := Fiber (m+1) 1

def piece (v : Slice m) (T : ℝ) (q : ℕ) :=
  exp (-T*cost v.val) * (jet v.val q T).det

theorem double_sum (w : Window (m+1) T) (hd : exp 7 * |D| < 1) :
    Summable (Function.uncurry (fun v : Slice m => fun q : ℕ => piece v T q * D^q)) := by
  have hm : Summable fun v : Slice m => exp (-cost v.val) :=
    (gauss (m+1)).summable.subtype (fun v => ∑ i, v i = 1)
  have hi := summable_geometric_of_lt_one (by positivity) hd
  apply (hm.mul_of_nonneg hi (fun i => by dsimp; positivity) (fun i => by dsimp; positivity)).of_norm_bounded
  rintro ⟨v,q⟩
  simp only [Function.uncurry,piece,Real.norm_eq_abs,abs_mul,abs_pow,abs_exp,mul_pow]
  have hp := mul_le_mul_of_nonneg_left (jet_free v.val q w) (exp_pos (-T*cost v.val)).le
  rw [← mul_assoc,← exp_add] at hp
  rw [← mul_assoc _ _ (|D|^q)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  apply exp_le_exp.mpr
  have h : 0 ≤ cost v.val := by unfold ShortTime.cost;positivity
  nlinarith [w.large]

def total (m : ℕ) (T : ℝ) (q : ℕ) := ∑' v : Slice m, piece v T q

theorem power_bank (w : Window (m+1) T) (hd : exp 7 * |D| < 1) :
    HasSum (fun q => total m T q * D^q) (bank m T D 1) := by
  have hs := double_sum w hd
  have he (v : Slice m) : HasSum (fun q => piece v T q * D^q)
      (exp (-T*cost v.val) * (openJets v.val T D).det) := by
    simpa only [piece,mul_assoc] using
      (jet_series v.val T D).mul_left (exp (-T*cost v.val))
  simp only [total,← tsum_mul_right]
  refine hs.prod_symm.prod.hasSum_iff.mpr ?_
  refine hs.tsum_comm.trans ?_
  exact tsum_congr fun v => (he v).tsum_eq


def amp (m : ℕ) (T : ℝ) (q : ℕ) :=
  (-1:ℝ)^m * exp T * total m T (q+m)

def profile (m : ℕ) (T D : ℝ) := K m T D * damp m T D

theorem K_continuous (m : ℕ) (ht : 0 < T) : Continuous (K m T) := by
  rw [K_space m ht]
  exact (Transitions.space_smooth _ (flip_pos ht) _).continuous.comp
    (continuous_id.smul continuous_const)

theorem profile_continuous (m : ℕ) (ht : 0 < T) :
    Continuous (profile m T) := by
  unfold profile damp
  apply (K_continuous m ht).mul
  exact Continuous.mul (by fun_prop) ((continuous_sinc.comp (by fun_prop : Continuous
    fun D : ℝ => π*D)).pow _)

theorem punctured : ∀ᶠ D in 𝓝[≠] (0:ℝ), ¬ wall D ∧ exp 7 * |D| < 1 := by
  have he : Tendsto (fun x : ℝ => sinc (π*x)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Function.comp_def] using ((continuous_sinc.comp (by fun_prop : Continuous fun D : ℝ => π*D)).continuousWithinAt
      (x := 0) (s := {0}ᶜ)).tendsto
  have hh : Tendsto (fun D : ℝ => exp 7 * |D|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun D : ℝ => exp 7 * |D|) by fun_prop).continuousWithinAt
      (x := 0) (s := {0}ᶜ)).tendsto
  filter_upwards [he.eventually_ne one_ne_zero,hh.eventually (gt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with D h h' hn
  refine ⟨fun h0 => h ?_,h'⟩
  simp [sinc_of_ne_zero (mul_ne_zero pi_pos.ne' (show D ≠ 0 from hn)),show sin (π*D) = 0 from h0]


theorem profile_series (w : Window (m+1) T) :
    Represents (fun q => prefactor m T * amp m T q) (profile m T) := by
  apply Represents.shift (m := m) (a := fun q => prefactor m T *
    ((-1:ℝ)^m * exp T * total m T q)) _ (profile_continuous m w.pos).continuousAt
  filter_upwards [punctured] with D h
  rw [profile,K_bank m w.pos h.1,signedBank]
  simpa only [mul_assoc] using (((power_bank w h.2).mul_left
    ((-1:ℝ)^m * exp T)).mul_left (prefactor m T))

theorem profile_derivative (w : Window (m+1) T) (q : ℕ) :
    iteratedDeriv q (profile m T) 0 = q.factorial * (prefactor m T * amp m T q) :=
  (profile_series w).derivative (profile_continuous m w.pos).continuousAt q
end
end HeatKernel.FirstFoot.EdgeJets
