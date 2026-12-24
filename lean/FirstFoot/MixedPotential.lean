/-
Identifying both logarithmic derivatives on the real axis.
-/
import FirstFoot.MixedEnergy

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {Y : Jets.Path m} {t : ℝ}

theorem Common.radial_eq (h : Common Y) (ht : 0 < t) (x : ℝ) :
    0 < (lower m).eval t x ∧
    (lower m).eval t x = (lower m).eval t 0 * exp x * radial (Y.tail ht) 0 x := by
  obtain ⟨u,hu,hf⟩ := h.ordinary _ ht
  simp only [hf,zero_add,one_mul,canon_real,Complex.ofReal_re,exp_zero,
    radial_self,mul_one]
  exact ⟨mul_pos (mul_pos hu (exp_pos _)) (radial_pos _ _ _),trivial⟩

theorem Common.log_eq (h : Common Y) (ht : 0 < t) (x : ℝ) :
    log ((lower m).eval t x) =
      log ((lower m).eval t 0) + x + energy (Y.X t) x - energy (Y.X t) 0 := by
  have hn := (h.radial_eq ht 0).1.ne'
  rw [(h.radial_eq ht x).2,log_mul (mul_ne_zero hn (exp_pos _).ne') (radial_pos _ _ _).ne',
    log_mul hn (exp_pos _).ne',Real.log_exp,difference]
  ring

theorem Common.horizontal (h : Common Y) (ht : 0 < t) (x : ℝ) :
    U m t x = ∑' i, -tiltTerm (Y.X t) x i := by
  have hd := ((lower m).derivative ht x).log (h.radial_eq ht x).1.ne'
  have ha := ((((hasDerivAt_id' x).const_add (log ((lower m).eval t 0))).fun_add
    (energy_deriv (Y.tail ht) x)).sub_const (energy (Y.X t) 0))
  have he := hd.unique (ha.congr_of_eventuallyEq (Eventually.of_forall (h.log_eq ht)))
  rw [U,tsum_neg,(mean_sum (Y.tail ht) x).tsum_eq,← Heat.slope,he]
  ring

def reference (Y : Jets.Path m) (t : ℝ) := V m t 0 - current Y t 0

theorem Common.vertical (h : Common Y) (ht : 0 < t) (hm : 0 < m) (x : ℝ) :
    V m t x = reference Y t + current Y t x := by
  have hd (z : ℝ) : HasDerivAt (fun s => log ((lower m).eval s z)) (V m t z) t :=
    (eval_time _ ht z).log (h.radial_eq ht z).1.ne'
  have ha := (((hd 0).add_const x).fun_add (h.energy_time ht hm x)).fun_sub
    (h.energy_time ht hm 0)
  have he := (hd x).unique (ha.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact h.log_eq hs x))
  unfold reference
  linarith only [he]

end Mixed

end
end HeatKernel.FirstFoot
