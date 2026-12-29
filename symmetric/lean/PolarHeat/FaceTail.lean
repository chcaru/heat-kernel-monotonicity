/-
Uniform logarithmic bounds localize both test integrals to the regular bridge center.
-/
import PolarHeat.FaceLocalization

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


/-- Gaussian upper bounds with arbitrarily small losses. Fixed
polynomials in reciprocal time can be absorbed in such losses. -/
structure Bounds (P : Patch V X) : Prop where
  heat : ∀ C η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x,
    C * (P.Y r x + ‖P.errorGrad r x‖) ≤ exp ((η-‖P.q+P.y x‖^2)/(4*r))
  source : ∀ η c : ℝ, 0 < η → 0 < c → ∀ᶠ t in 𝓝[>] (0:ℝ),
    exp ((-‖P.q‖^2-η)/(4*t)) ≤ c*t*P.Y t P.base
  scale : ∀ η : ℝ, 0 < η → ∀ᶠ u in 𝓝[>] (0:ℝ), P.normalization u ≤ exp (η/(4*u))

lemma shrink {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => a*t) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht : Tendsto (fun t : ℝ => a*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id : Continuous (fun t => a*t)).tendsto 0)
        (s := Set.Ioi 0))
  exact tendsto_nhdsWithin_iff.mpr ⟨ht,
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).mono fun _ h => mul_pos ha h⟩

lemma square_identity (P : Patch V X) (x) (he : 0 < ε) (he' : ε < 1) (ht : 0 < t) :
    ‖P.y x‖^2/(4*(ε*t)) + ‖P.q+P.y x‖^2/(4*((1-ε)*t)) =
    ‖P.q‖^2/(4*t) + ‖P.offset ε x‖^2/(4*ε*(1-ε)*t) := by
  have hm := sub_pos.mpr he'
  rw [offset,norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_comm (P.y x) P.q]
  field_simp
  ring

lemma exponent_gap (P : Patch V X) (x) {δ : ℝ} (hδ : 0 < δ)
    (he : 0 < ε) (he' : ε < 1) (ht : 0 < t) (hx : δ ≤ ‖P.offset ε x‖) :
    δ^2/3/(4*(ε*t)) + -‖P.y x‖^2/(4*(ε*t)) +
      (δ^2/3 - ‖P.q+P.y x‖^2)/(4*((1-ε)*t)) ≤ (-‖P.q‖^2-δ^2/3)/(4*t) := by
  have hm := sub_pos.mpr he'
  have hb : ε*(1-ε) ≤ 1 := mul_le_one₀ he'.le hm.le (by linarith)
  have hd : δ^2 * ε * (1-ε) ≤ ‖P.offset ε x‖^2 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right (sq_nonneg _) hb).trans (sq_le_sq₀ hδ.le (norm_nonneg _) |>.mpr hx)
  have hs := P.square_identity x he he' ht
  field_simp at hs ⊢
  linarith only [hs,hd,sq_le_sq₀ hδ.le (norm_nonneg _) |>.mpr hx,sq_nonneg δ]


lemma Bounds.outside (h : Bounds P) {δ : ℝ} (hδ : 0 < δ)
    (he : 0 < ε) (he' : ε < 1) (C : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, δ ≤ ‖P.offset ε x‖ →
      P.gaussian (ε*t) x * (C*(P.Y (t-ε*t) x + ‖P.errorGrad (t-ε*t) x‖)) ≤ ε*t*P.I t 0 := by
  have hd : 0 < δ^2/3 := by positivity
  have hs := (shrink he).eventually (h.scale _ hd)
  have hv := (shrink (sub_pos.mpr he')).eventually (h.heat C _ hd)
  filter_upwards [hs,hv,h.source _ ε hd he,self_mem_nhdsWithin] with t hu hr hl ht x hx
  rw [zero_I,show t-ε*t = (1-ε)*t by ring]
  refine le_trans (mul_le_mul_of_nonneg_left (hr x)
    (P.positive_gaussian (mul_pos he ht) x).le) ?_
  refine le_trans ?_ hl
  unfold gaussian
  simp only [ContinuousMap.coe_mk]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (exp_pos _).le) (exp_pos _).le) ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  exact P.exponent_gap x hδ he he' ht hx

end Patch
end
end PolarHeat.Face
