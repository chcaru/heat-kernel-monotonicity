/-
Recover the coefficient at winding one. Constant modes in the
center term are arbitrary and disappear exactly in this extraction.
-/
import FootCurvature.Rescale

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

variable {c v y a b u w : ℝ} {d r k : ℕ} {P Q : ℝ → Coeff}
variable {F G : ℝ → ℝ → ℝ} {A B : ℝ → ℝ}

def spike (a : ℝ) (j : ℤ) := if j = 0 then a else 0

theorem spike_sum (a x : ℝ) : HasSum (stretch x (spike a)) a := by
  refine (hasSum_ite_eq (0:ℤ) a).congr_fun fun j => ?_
  by_cases h : j = 0 <;> simp [stretch,spike,h]

theorem spike_rapid (a : ℝ) : Rapid (spike a) := fun _ => (spike_sum a _).summable

theorem spike_value (a x : ℝ) : Wronskians.value 0 (spike a) x = a := by
  rw [Wronskians.value,series_real,Complex.ofReal_re,totalSum,(spike_sum a _).tsum_eq]

theorem stretch_twice (p : Coeff) (x z : ℝ) :
    stretch x (stretch z p) = stretch (z+x) p := by
  funext j
  rw [stretch,stretch,stretch,← mul_assoc,← exp_add,mul_add,add_comm]

theorem tilt_rapid {p : Coeff} (hp : Rapid p) (z : ℝ) :
    Rapid (stretch z p) := fun x => by rw [stretch_twice]; exact hp _

theorem tilt_value (p : Coeff) (z x : ℝ) :
    Wronskians.value 0 (stretch z p) x = Wronskians.value 0 p (z+x) := by
  rw [Wronskians.value,Wronskians.value,series_real,series_real,sub_zero,sub_zero,stretch_twice]

theorem Response.extract (hf : Response c d F a b)
    (hr : ∀ᶠ t in atTop, Rapid (P t))
    (he : ∀ᶠ t in atTop, ∀ x, Wronskians.value 0 (P t) x = F t x) :
    Tendsto (fun t => (factor c d t)⁻¹ * P t 1) atTop (𝓝 b) := by
  obtain ⟨A,_,Q,hq,hf⟩ := hf
  refine hq.1.congr' ?_
  filter_upwards [hr,he,hf,hq.regular,eventually_gt_atTop (0:ℝ)] with t ht hs ha hg hpos
  have hh : P t = spike (A t) + factor c d t • Q t := by
    refine determine (c := 0) ht (rapid_add (spike_rapid _) (rapid_smul hg _)) fun x => ?_
    rw [hs,ha,Radial.add_value (spike_rapid _) (rapid_smul hg _),spike_value,value_scale]
  have hn : factor c d t ≠ 0 := by unfold factor; positivity
  simp only [hh,Pi.add_apply,spike,one_ne_zero,ite_false,zero_add,Pi.smul_apply,smul_eq_mul,
    inv_mul_cancel_left₀ hn]

end
end HeatKernel.FirstFoot.FootCurvature
