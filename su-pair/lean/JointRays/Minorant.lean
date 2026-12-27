/-
A common bound for the endpoint slope. Allow a small multiple of
the normalizing weight at the earliest times. At intermediate times
we only need nonnegativity.
-/
import JointRays.Controls

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

theorem minorant (hd : 2 ≤ d) (hb : 0 < b) (ha : 0 < a) (h : Light d b) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[<] (projection d),
    ∀ t, 0 < t →
      (projection d-y) * (A * (Set.Ici a).indicator (envelope (d+2) b) t -
        ε * envelope (d+2) b t) ≤ velocity (by omega) (axis d y) t (endpoint d y) := by
  obtain ⟨B,hB,h₁⟩ := endpoint_rate hd ha
  let A := B * exp (-CommonRay.gap (d+2))
  refine ⟨A,mul_pos hB (exp_pos _),fun ε hε => ?_⟩
  obtain ⟨δ,hδ,h₂⟩ := h ε hε
  obtain ⟨D,hD,h₃⟩ := endpoint_rate hd hδ
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  filter_upwards [h₁,h₂,h₃,Ioo_mem_nhdsLT hp] with y hy hδ' hy' hh
  intro t ht
  have hu := sub_pos.mpr hh.2
  have hv := mul_pos hε (envelope_pos (d+2) b t)
  rcases le_or_gt a t with hat|hat
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hat)]
    refine le_trans ?_ (hy _ hat)
    rw [mul_right_comm B (projection d-y), mul_comm (B * fast _ _)]
    apply mul_le_mul_of_nonneg_left _ hu.le
    apply (sub_le_self _ hv.le).trans
    unfold A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (envelope_at_most (by omega) hb ht) hB.le
  rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr hat.not_ge),mul_zero,zero_sub]
  rcases le_or_gt δ t with hδt|hδt
  · exact (mul_nonpos_of_nonneg_of_nonpos hu.le (neg_nonpos.mpr hv.le)).trans
      ((mul_pos (mul_pos hD hu) (exp_pos _)).le.trans (hy' _ hδt))
  have he := mul_le_mul_of_nonneg_left (hδ' _ ⟨ht,hδt⟩) hu.le
  rw [axis_velocity d ht,radial_identity d ht _ hh.1 (by linarith [hh.2]),mul_div_assoc,
    ← edge_velocity d ht]
  linarith

theorem integrate_bound (hν : Admissible n ν) (hb : 0 < b) (hc : 0 < C)
    (he : Balance n b a C ν) {A u : ℝ} (hA : 0 < A) (hu : 0 ≤ u)
    {f : ℝ → ℝ} (hf : Integrable f ν)
    (h : ∀ t, 0 < t → u * (A * (Set.Ici a).indicator (envelope n b) t -
        A/(2*C) * envelope n b t) ≤ f t) :
    A/(2*C) * u * mass n b ν ≤ ∫ t, f t ∂ν := by
  let ε := A/(2*C)
  have h₁ := (late_int hν hb a).const_mul A
  have h₂ := (hν.moment b hb).const_mul ε
  have hh := integral_mono_ae ((h₁.sub h₂).const_mul u) hf (hν.support.mono h)
  rw [integral_const_mul] at hh
  simp only [Pi.sub_apply,integral_sub h₁ h₂,integral_const_mul] at hh
  change u * (A * late n b a ν - ε * mass n b ν) ≤ _ at hh
  apply le_trans _ hh
  rw [mul_comm _ u,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hu
  have hp := mul_le_mul_of_nonneg_left he (div_pos hA hc).le
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at hp
  unfold ε
  rw [show A/(2*C) = (A/C)/2 by ring]
  linarith

end
end HeatKernel.FirstFoot.JointRays
