/-
Normalization of the face profile and polynomial absorption by Gaussian decay.
-/
import PolarHeat.ConeEndpoint
import PolarHeat.GaussianPowers

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

def P (R : ι → Factor V) (q d : V) (t s : ℝ) :=
  reversePulse (order R q) t (q + s • d)

lemma P_pos (R : ι → Factor V) (q d : V) (ht : 0 < t) (s : ℝ) :
    0 < P R q d t s := reversePulse_pos _ ht _

lemma P_smooth (R : ι → Factor V) (q d : V) (t : ℝ) :
    ContDiff ℝ ∞ (P R q d t) :=
  (reversePulse_smooth _ _).comp (contDiff_const.add (contDiff_id.smul contDiff_const))

lemma P_slope (R : ι → Factor V) (q d : V) (t s : ℝ) :
    HasDerivAt (P R q d t) (P R q d t s / t * (⟪q+s • d,d⟫/2)) s := by
  have he : HasDerivAt (fun v : ℝ => q+v • d) d s := by
    simpa using! ((hasDerivAt_id' s).smul_const d).const_add q
  unfold P
  rw [← reversePulse_first]
  exact ((reversePulse_smooth _ _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s he

lemma P_eq (R : ι → Factor V) (q d : V) (t s : ℝ) :
    P R q d t s = t^(order R q) * exp (‖q+s • d‖^2/(4*t)) := by
  rw [P,reversePulse,heatPhase_eq]
  congr 2
  ring

lemma rpow_gain {r : ℝ} (hr : 0 < r) (c b : ℝ) (n : ℕ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), c * u^b * exp (-r/(4*u)) ≤ u^n := by
  filter_upwards [gaussian_loss hr c (b-n),self_mem_nhdsWithin] with u hu hp
  change 0 < u at hp
  rw [rpow_sub hp,rpow_natCast,← mul_div_assoc,div_le_iff₀ (pow_pos hp _)] at hu
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (u^n)]
  exact hu

lemma moving_base (d q : V) :
    ∀ᶠ s in 𝓝 (0:ℝ), ‖q+s • d‖^2 ≤ ‖q‖^2+1 := by
  have he : Continuous (fun s : ℝ => ‖q+s • d‖^2) := by fun_prop
  exact he.continuousAt.eventually (ge_mem_nhds (by simp))
end
end PolarHeat.Stratum
