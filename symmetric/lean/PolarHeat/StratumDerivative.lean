/-
On a perpendicular edge the normalized derivative tests the first nonzero coefficient.
-/
import PolarHeat.StratumJet
import PolarHeat.StratumLine

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

lemma first_limit {u : ℝ → ℝ} {a b : ℝ}
    (h : Tendsto (fun t => (u t-a)/t) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto u (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh := (ht.mul h).add_const a
  rw [zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [id,mul_div_cancel₀ _ (show 0 < t from ht).ne',sub_add_cancel]

lemma Expansion.nonzero (h : Expansion f (fun _ => 1) b) {k : ℝ}
    (hn : k ≠ 0 ∨ deriv b 0 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), deriv (f t) 0 + k * f t 0 ≠ 0 := by
  obtain ⟨ha,hb⟩ := h.at_zero.self_of_nhds
  simp only [deriv_const'] at hb
  by_cases hk : k = 0
  · simp only [sub_zero] at hb
    filter_upwards [hb.eventually_ne (hn.resolve_left (not_not.mpr hk))] with t ht
    rw [hk,zero_mul,add_zero]
    exact left_ne_zero_of_mul (by simpa only [div_eq_mul_inv] using ht)
  have he := (first_limit (u := fun t => deriv (f t) 0) hb).add ((first_limit ha).const_mul k)
  rw [mul_one,zero_add] at he
  exact he.eventually_ne hk

set_option maxHeartbeats 500000 in
lemma normal_derivative (hh : Line R q d) (ho : ⟪q,d⟫ = 0)
    (hg : DifferentiableAt ℝ (G t) q) (hz : fderiv ℝ (G t) q d = 0)
    {c : ℝ} (hc : 0 < c) :
    let u (s : ℝ) := scaledFace R G q d t s / (c * amp R (q+s • d))
    deriv u 0 + ampSlope R q d * u 0 = 0 := by
  have hp : 0 < amp R q := exp_pos _
  have hj := fixed_line ((reversePulse_smooth (order R q) t).differentiable (by simp) q) d
  rw [reversePulse_first,ho] at hj
  have he := ((fixed_line hg d).mul hj).div (hh.derivative.const_mul c)
    (show c * amp R (q+(0:ℝ) • d) ≠ 0 by simpa using (mul_pos hc hp).ne')
  have hu : deriv (fun s : ℝ => scaledFace R G q d t s / (c * amp R (q+s • d))) 0 =
      _ := he.deriv
  dsimp only
  rw [hu,hz]
  simp only [zero_smul,add_zero,zero_div,mul_zero,zero_mul,Pi.mul_apply,scaledFace]
  field_simp
  ring
end
end PolarHeat.Stratum
