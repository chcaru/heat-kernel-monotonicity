/-
Sums over active off-cut lifts in normal and tangential directions.
-/
import PolarHeat.SeparateSheets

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
include h tr p

open scoped Classical in
omit [Fintype τ] in
lemma one_limit {a : ℝ → ℝ} {b : ℝ} {B : V → ℝ} (v : V)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 b))
    (hc : ∀ c ∈ s, Tendsto (fun t => a t *
      (scale σ (‖x‖ ^ 2 / 2) t * fderiv ℝ (G c t) x v)) (𝓝[>] 0) (𝓝 (B c))) (i : τ) :
    Tendsto (fun t => a t * (scale σ (‖x‖ ^ 2 / 2) t * fderiv ℝ (G (W i) t) x v))
      (𝓝[>] 0) (𝓝 (∑ c ∈ s, if c - W i ∈ Q then B c else 0)) := by
  by_cases he : ∃ c ∈ s, c - W i ∈ Q
  · obtain ⟨c,hc',hd⟩ := he
    rw [sum_eq_single_of_mem c hc',if_pos hd,← p.congr _ _ hd]
    · exact hc _ hc'
    intro y hy hn
    exact if_neg (fun e => hn (h.same hc' hd y hy e))
  rw [sum_eq_zero (fun c hc => if_neg (fun hn => he ⟨c,hc,hn⟩))]
  simpa using! ha.mul (p.far_grad (h.distant tr he) v)

theorem limit {a : ℝ → ℝ} {b : ℝ} {B : V → ℝ} (v : V)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 b))
    (hc : ∀ c ∈ s, Tendsto (fun t => a t *
      (scale σ (‖x‖ ^ 2 / 2) t * fderiv ℝ (G c t) x v)) (𝓝[>] 0) (𝓝 (B c))) :
    Tendsto (fun t => (a t * scale σ (‖x‖ ^ 2 / 2) t) *
      fderiv ℝ (totalKernel G W t) x v) (𝓝[>] 0) (𝓝 (∑ c ∈ s, B c)) := by
  classical
  have hl := tendsto_finsetSum univ (fun i _ => h.one_limit tr p v ha hc i)
  rw [h.count tr] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold totalKernel
  rw [fderiv_fun_sum (A := fun i => G (W i) t) (fun _ _ =>
    (p.smooth _ _ ht).differentiable (by norm_num) x),_root_.sum_apply,
    ← mul_sum,← mul_sum,mul_assoc]

theorem normal (v : V) :
    Tendsto (fun t => (2*t * scale σ (‖x‖ ^ 2 / 2) t) *
      fderiv ℝ (totalKernel G W t) x v) (𝓝[>] 0) (𝓝 (∑ c ∈ s, -⟪x-c,v⟫ * amp R (x-c))) := by
  refine h.limit tr p v time_two ?_
  intro c hc
  exact ((h.off tr p hc).derivative v).congr (fun _ => mul_left_comm ..)

theorem tangent (ht : ∀ c ∈ s, ⟪x-c,v⟫ = 0) :
    Tendsto (fun t => scale σ (‖x‖ ^ 2 / 2) t *
      fderiv ℝ (totalKernel G W t) x v) (𝓝[>] 0)
        (𝓝 (∑ c ∈ s, amp R (x-c) * ampSlope R (x-c) v)) := by
  simpa only [one_mul] using h.limit tr p v (B := fun c => amp R (x-c) * ampSlope R (x-c) v)
    (tendsto_const_nhds (x := (1:ℝ))) (fun c hc => by
      simpa using (h.off tr p hc).tangent (ht c hc))

end Location
end
end PolarHeat
