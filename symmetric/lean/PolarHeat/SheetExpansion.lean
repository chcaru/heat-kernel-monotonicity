/-
The off-cut jet and distant derivative estimates, stated before summing over a transversal.
-/
import PolarHeat.CosetSystem
import PolarHeat.HeatUpper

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

lemma second_sum_on {f : τ → V → ℝ} {s : Finset τ}
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (x v w : V) :
    second (fun y => ∑ i ∈ s, f i y) x v w = ∑ i ∈ s, second (f i) x v w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [second]
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, ContDiff ℝ 2 (f j) := fun _ hj => hf _ (mem_insert_of_mem hj)
    simp only [sum_insert hi,second_add (hf i (mem_insert_self ..)) (ContDiff.sum h),ih h]

structure SheetExpansion (Q : Submodule ℤ V) (R : ι → Factor V) (σ : ℝ → ℝ)
    (G : V → ℝ → V → ℝ) : Prop where
  smooth : ∀ c t, 0 < t → ContDiff ℝ 2 (G c t)
  congr : ∀ c w, c-w ∈ Q → G c = G w
  size : ∀ᶠ t in 𝓝[>] (0:ℝ), |σ t| ≤ 1
  regular : ∀ c x, InCell Q (x-c) → Single Q (x-c) →
    OffCut R (scale σ (‖x-c‖ ^ 2 / 2)) (G c) c x
  gradient : ∀ c x v, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
    |fderiv ℝ (G c t) x v| ≤ exp ((ε - 2 * cost Q c x) / (4*t))
  hessian : ∀ c x v w, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
    |second (G c t) x v w| ≤ exp ((ε - 2 * cost Q c x) / (4*t))

def totalKernel [Fintype τ] (G : V → ℝ → V → ℝ) (W : τ → V)
    (t : ℝ) (x : V) := ∑ i, G (W i) t x

namespace SheetExpansion

variable (p : SheetExpansion Q R σ G)
include p

lemma far {e : ℝ} (h : e < cost Q c x) (v w : V) :
    Tendsto (fun t => scale σ e t * second (G c t) x v w) (𝓝[>] 0) (𝓝 0) :=
  split_decay (by linarith : 2*e < 2*cost Q c x) p.size (p.hessian c x v w)

lemma far_grad {e : ℝ} (h : e < cost Q c x) (v : V) :
    Tendsto (fun t => scale σ e t * fderiv ℝ (G c t) x v) (𝓝[>] 0) (𝓝 0) :=
  split_decay (by linarith : 2*e < 2*cost Q c x) p.size (p.gradient c x v)

lemma negligible (s : Finset τ) {e : ℝ}
    (h : ∀ i ∈ s, e < cost Q (W i) x) (v w : V) :
    Tendsto (fun t => 2*t * (scale σ e t * second (fun y => ∑ i ∈ s, G (W i) t y) x v w))
      (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_finsetSum s (f := fun i t => scale σ e t * second (G (W i) t) x v w)
    (a := fun _ => 0) (fun i hi => p.far (h i hi) v w)
  have hl := time_two.mul ht
  rw [zero_mul] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [second_sum_on (f := fun i => G (W i) t) (fun i _ => p.smooth _ _ ht'),← mul_sum]

end SheetExpansion
end
end PolarHeat
