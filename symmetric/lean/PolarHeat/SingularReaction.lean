/-
The action of one Hessian summand on the gradient has at most a simple pole, cancelled by any positive integer multiplicity.
-/
import PolarHeat.NeumannVanishing

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Stratum
variable {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {L : Submodule ℤ V} {r : Factor V}

def rootTerm (r : Factor V) (f : V → ℝ) (x : V) :=
  (r.weight x * D r.a f x) • r.a

lemma root_estimate (hb : ∀ x, r.Singular x → D r.a f x = 0) (x : V) :
    |sin (r.phase x)| * ‖rootTerm r f x‖ ≤
      r.m * π^2 * |quotient r f x| * ‖r.a‖ := by
  have hm := r.nonneg
  rw [rootTerm,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (r.weight_nonneg _),
    quotient_eq hb x,abs_mul,Factor.weight,← sq_abs (sin (r.phase x))]
  rcases (abs_nonneg (sin (r.phase x))).eq_or_lt with h|h
  · rw [← h,zero_mul]
    positivity
  generalize |sin (r.phase x)| = a at *
  exact le_of_eq (by field_simp)

lemma estimate_both (hr : r.a ≠ 0) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ x, r.Singular x → D r.a f x = 0) (hc : IsCompact S) :
    ∃ C > 0, ∀ x ∈ S,
      (¬ r.Singular x → ‖rootTerm r f x‖ ≤ C / separation r x) ∧
      |sin (r.phase x)| * ‖rootTerm r f x‖ ≤ C := by
  obtain ⟨M,h⟩ := hc.exists_bound_of_continuousOn
    (quotient_smooth hr hf hb).continuous.continuousOn
  let K := r.m * π^2 * |M| * ‖r.a‖
  have hm := r.nonneg
  have hp := norm_pos_iff.mpr hr
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K + K/(2*‖r.a‖)+1,by positivity,fun x hx => ?_⟩
  have he : |sin (r.phase x)| * ‖rootTerm r f x‖ ≤ K := by
    refine (root_estimate hb x).trans ?_
    unfold K
    gcongr _ * _ * ?_ * _
    exact (show |quotient r f x| ≤ M by simpa using h x hx).trans (le_abs_self _)
  have hK : 0 ≤ K/(2*‖r.a‖) := by positivity
  refine ⟨fun h₀ => ?_,by linarith⟩
  rw [le_div_iff₀ (separation_pos h₀)]
  refine le_trans (b := K/(2*‖r.a‖)) ?_ (by linarith)
  rw [le_div_iff₀' (by positivity),mul_comm ‖rootTerm r f x‖,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (sine_lower hr x) (norm_nonneg _)).trans he

end
end PolarHeat.Chamber
