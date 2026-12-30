/-
The total leading amplitude at a finite family of distinct off-cut lifts.
-/
import PolarHeat.ContactLimit

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {σ : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

variable {s : Finset V} [FiniteDimensional ℝ V] [DiscreteTopology Q] [Fintype τ]

namespace Location

variable (h : Location L Q x s) (tr : Transversal L Q W) (p : SheetExpansion Q R σ G)
    (hf : ∀ c, ‖x‖ ^ 2 / 2 < cost Q c x →
      Tendsto (fun t => scale σ (‖x‖ ^ 2 / 2) t * G c t x) (𝓝[>] 0) (𝓝 0))
include h tr p hf

open scoped Classical in
omit [Fintype τ] in
lemma one_value (i : τ) :
    Tendsto (fun t => scale σ (‖x‖ ^ 2 / 2) t * G (W i) t x)
      (𝓝[>] 0) (𝓝 (∑ c ∈ s, if c - W i ∈ Q then amp R (x-c) else 0)) := by
  by_cases he : ∃ c ∈ s, c - W i ∈ Q
  · obtain ⟨c,hc,hd⟩ := he
    rw [sum_eq_single_of_mem c hc,if_pos hd,← p.congr _ _ hd]
    · exact (h.off tr p hc).value
    intro y hy hn
    exact if_neg (fun e => hn (h.same hc hd y hy e))
  rw [sum_eq_zero (fun c hc => if_neg (fun hn => he ⟨c,hc,hn⟩))]
  exact hf _ (h.distant tr he)

theorem total_value :
    Tendsto (fun t => scale σ (‖x‖ ^ 2 / 2) t * totalKernel G W t x)
      (𝓝[>] 0) (𝓝 (∑ c ∈ s, amp R (x-c))) := by
  classical
  have hl := tendsto_finsetSum univ (fun i _ => h.one_value tr p hf i)
  rw [h.count tr] at hl
  simpa only [totalKernel,mul_sum] using hl

end Location
end
end PolarHeat
