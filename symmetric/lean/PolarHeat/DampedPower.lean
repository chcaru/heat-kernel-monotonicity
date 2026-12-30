/-
Positive time powers and Gaussian decay across the zero-time boundary.
-/
import PolarHeat.GaussianPowers

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Real

namespace Damp

variable {H : E → ℝ} {a : ℝ} {q : ℝ × E}

def value (H : E → ℝ) (a : ℝ) (q : ℝ × E) : ℝ :=
  if 0 < q.1 then q.1 ^ a * exp (-H q.2 / q.1) else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma zero (ht : q.1 ≤ 0) (H : E → ℝ) (a : ℝ) : value H a q = 0 :=
  if_neg (not_lt.mpr ht)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma split (H : E → ℝ) (a : ℝ) (q : ℝ × E) :
    value H a q = value H (a-1) q * q.1 := by
  rcases lt_or_ge 0 q.1 with h|h
  · rw [value,value,if_pos h,if_pos h,rpow_sub_one h.ne']
    field_simp
  rw [zero h,zero h,zero_mul]

omit [NormedSpace ℝ E] in
lemma vanish (h : Continuous H) (hp : ∀ y, 0 ≤ H y) (ht : q.1 = 0)
    (ha : 0 < a ∨ 0 < H q.2) : Tendsto (value H a) (𝓝 q) (𝓝 0) := by
  have hc : ∃ c, 0 ≤ c ∧ (0 < c ∨ 0 < a) ∧ ∀ᶠ v in 𝓝 q, c ≤ H v.2 := by
    rcases ha with ha|ha
    · exact ⟨0,le_rfl,Or.inr ha,Eventually.of_forall (fun _ => hp _)⟩
    exact ⟨H q.2 / 2,(half_pos ha).le,Or.inl (half_pos ha),
      ((h.continuousAt.comp continuousAt_snd).eventually
        (lt_mem_nhds (half_lt_self ha))).mono fun _ hv => le_of_lt hv⟩
  obtain ⟨c,hc,hg,hb⟩ := hc
  have hz : Tendsto (fun t : ℝ => t^a * exp (-c/t)) (𝓝[>] 0) (𝓝 0) := by
    rcases hc.eq_or_lt with he|he
    · subst c
      have h₁ := hg.resolve_left (lt_irrefl _)
      simpa [zero_rpow h₁.ne'] using
        ((continuousAt_rpow_const 0 a (Or.inr h₁.le)).continuousWithinAt (s := Set.Ioi 0)).tendsto
    have hu := Riemann.gaussian_power (show 0 < 4*c by positivity) a
    apply hu.congr'
    filter_upwards with t
    rw [show -(4*c)/(4*t) = -c/t by ring]
  rw [tendsto_order]
  constructor
  · intro b hb'
    exact Eventually.of_forall fun x => hb'.trans_le (by unfold value;split <;> positivity)
  intro b hb'
  have he := eventually_nhdsWithin_iff.mp (hz.eventually (gt_mem_nhds hb'))
  have hf := (continuousAt_fst (p := q)).tendsto
  rw [ht] at hf
  filter_upwards [hb,hf.eventually he] with x hx hx'
  rcases lt_or_ge 0 x.1 with ht'|ht'
  · rw [value,if_pos ht']
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hx) ht'.le)) (rpow_nonneg ht'.le a)).trans_lt (hx' ht')
  rw [zero ht']
  exact hb'
end Damp
end
end PolarHeat.Geometry
