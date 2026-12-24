/-
The period sum controls the origin and supplies a genuine continuous path through time zero.
-/
import FirstFoot.ZeroVelocity

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n m r σ : ℕ} {X : ℤ → ℝ} {T a y : ℝ}

theorem size (hr : OrderedLift n T X) (ht : 0 < T) (hs : trace n X = a*T) (i : ℤ) :
    (a+2*i)/n*T-2*T ≤ X i ∧ X i ≤ (a+2*i)/n*T := by
  have hn : (0:ℝ) < n := by exact_mod_cast hr.degree_pos ht
  have ha := sum_le_sum (s := range n) (f := fun _ => X i)
    (g := fun j : ℕ => X (j+i)) (fun j _ => hr.strict.monotone (by omega))
  have hb := sum_le_sum (s := range n) (f := fun j : ℕ => X (j+i))
    (g := fun _ => X (i+n)) (fun j hj => hr.strict.monotone (by rw [mem_range] at hj; omega))
  have he := shift_trace hr i
  rw [hs] at he
  simp only [trace] at he
  rw [sum_const,card_range,nsmul_eq_mul,he] at ha
  rw [sum_const,card_range,nsmul_eq_mul,hr.shift,he] at hb
  rw [div_mul_eq_mul_div,sub_le_iff_le_add,div_le_iff₀ hn,le_div_iff₀ hn]
  constructor <;> linarith

theorem origin {Z : ℝ → ℤ → ℝ} (hr : ∀ t, 0 < t → OrderedLift n t (Z t))
    (hs : ∀ t, 0 < t → trace n (Z t) = a*t) (h0 : ∀ i, Z 0 i = 0) (i : ℤ) :
    ContinuousWithinAt (fun t => Z t i) (Set.Ici 0) 0 := by
  have he : Tendsto (fun t : ℝ => t) (𝓝[≥] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := he.const_mul ((a+2*i)/n)
  have hl := hu.sub (he.const_mul 2)
  simp only [mul_zero,sub_zero] at hu hl
  have hb : ∀ᶠ t in 𝓝[≥] (0:ℝ), (a+2*i)/n*t-2*t ≤ Z t i ∧ Z t i ≤ (a+2*i)/n*t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rcases (Set.mem_Ici.mp ht).eq_or_lt with h|h
    · rw [← h]; simp [h0]
    exact size (hr t h) h (hs t h) i
  change Tendsto (fun t => Z t i) _ (𝓝 (Z 0 i))
  rw [h0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2)

theorem path {Z : ℝ → ℤ → ℝ} (hh : ∀ t (ht : 0 < t), Roots m r σ y ht (Z t))
    (hz : ∀ i, Z 0 i = 0) :
    ∃ P : Jets.Path (m+r), P.X = Z := by
  have hc (i : ℤ) : ContinuousOn (fun t => Z t i) (Set.Ici 0) := by
    intro t ht
    rcases (Set.mem_Ici.mp ht).eq_or_lt with he|he
    · rw [← he]
      exact origin (fun t ht => (hh t ht).row) (fun t ht => (hh t ht).trace_sum) hz i
    exact (label_velocity hh i he).continuousAt.continuousWithinAt
  exact ⟨⟨Z,fun t i => speed (bank m (σ+1) y r) t (Z t i),
    fun t ht => (hh t ht).row,hc,hz,fun i _ ht => label_velocity hh i ht⟩,rfl⟩

end ThetaRows

end
end HeatKernel.FirstFoot
