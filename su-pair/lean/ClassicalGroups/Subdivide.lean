/-
Lower bound for the length of any continuous path, using all polygonal
sums of Frobenius chords. A uniform subdivision suffices for the lower bound.
-/
import ClassicalGroups.Comparison

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {γ : ℝ → M.El} {L : ℝ}

def LengthLE (γ : ℝ → M.El) (L : ℝ) :=
  (∀ t ∈ Set.Icc (0:ℝ) 1,
    Tendsto (fun s => M.chord (γ s) (γ t)) (𝓝[Set.Icc 0 1] t) (𝓝 0)) ∧
  ∀ (n : ℕ) (p : ℕ → ℝ), p 0 = 0 → p n = 1 → MonotoneOn p (Set.Iic n) →
    ∑ i ∈ range n, M.chord (γ (p i)) (γ (p (i+1))) ≤ L

theorem chord_continuous_iff (γ : ℝ → M.El) :
    (∀ t ∈ Set.Icc (0:ℝ) 1,
      Tendsto (fun s => M.chord (γ s) (γ t)) (𝓝[Set.Icc 0 1] t) (𝓝 0)) ↔
    letI := M.metric
    ContinuousOn γ (Set.Icc (0:ℝ) 1) := by
  letI := M.metric
  refine ⟨fun h t ht => tendsto_iff_dist_tendsto_zero.mpr ?_,fun h t ht => ?_⟩
  · exact squeeze_zero (fun _ => M.dist_nn _ _) (fun _ => M.chord_lower _ _)
      (by simpa using (h t ht).const_mul (π/2))
  · exact squeeze_zero (fun _ => M.chord_nn _ _) (fun _ => M.chord_le _ _)
      (tendsto_iff_dist_tendsto_zero.mp (h t ht))

theorem length_lower (h : M.LengthLE γ L) : M.dist (γ 0) (γ 1) ≤ L := by
  letI := M.metric
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous ((M.chord_continuous_iff γ).mp h.1)
  suffices hh : ∀ a : ℝ, 1 < a → M.dist (γ 0) (γ 1) ≤ a * L by
    exact ge_of_tendsto (x := 𝓝[>] (1:ℝ)) (f := fun a => a * L) (b := M.dist (γ 0) (γ 1))
      (by simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)
        (a := (1:ℝ)))).mul_const L)) (eventually_mem_nhdsWithin.mono fun _ ha => hh _ ha)
  intro a ha
  obtain ⟨δ,hδ,he⟩ := M.chord_local ha
  obtain ⟨ε,hε,hc⟩ := Metric.uniformContinuousOn_iff.mp hu _ hδ
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  let p := fun i : ℕ => (i:ℝ) / (n+1:ℝ)
  have hp : Monotone p := fun i j hj =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)
  have hz : p 0 = 0 := by simp [p]
  have h1 : p (n+1) = 1 := by simp [p,div_self (show (n:ℝ)+1 ≠ 0 by positivity)]
  have hm {i : ℕ} (hi : i ≤ n+1) : p i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨hz ▸ hp (Nat.zero_le _),h1 ▸ hp hi⟩
  have hs : M.dist (γ (p 0)) (γ (p (n+1))) ≤
      ∑ i ∈ range (n+1), M.dist (γ (p i)) (γ (p (i+1))) :=
    dist_le_range_sum_dist (γ ∘ p) (n+1)
  rw [hz,h1] at hs
  refine hs.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.2 _ _ hz h1 (hp.monotoneOn _)) (by linarith : 0 ≤ a)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => he _ _ (hc _ (hm (mem_range.mp hi).le) _ (hm (mem_range.mp hi)) ?_)
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hp i.le_succ))]
  simpa [p,← sub_div] using hn
end Model

end Polar
end
end HeatKernel.ClassicalGroups
