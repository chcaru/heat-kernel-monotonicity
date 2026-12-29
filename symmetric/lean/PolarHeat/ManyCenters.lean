/-
Each sufficiently small ball about a minimizing midpoint gives a
uniform positive contribution. Infinitely many midpoints force
divergence even without a dimension estimate on their set.
-/
import PolarHeat.BridgeAverage

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

open Metric

variable [BorelSpace X] [IsFiniteMeasure μ]

lemma disjoint_sum {f : X → ℝ} (hf : Integrable f μ) (hp : ∀ x, 0 ≤ f x)
    {s : Finset X} {r B b : ℝ}
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r < dist x y)
    (hv : ∀ x ∈ s, b ≤ μ.real (ball x r) * B)
    (hw : ∀ x ∈ s, ∀ y ∈ ball x r, B ≤ f y) :
    (s.card : ℝ) * b ≤ ∫ y, f y ∂μ := by
  classical
  let g := fun (x : X) => (ball x r).indicator (fun _ => B)
  have hi (x) (_ : x ∈ s) : Integrable (g x) μ :=
    (integrable_const _).indicator isOpen_ball.measurableSet
  have hl (x) (hx : x ∈ s) : b ≤ ∫ y, g x y ∂μ := by
    rw [show g x = _ from rfl, integral_indicator isOpen_ball.measurableSet, setIntegral_const,
      smul_eq_mul]
    exact hv x hx
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum hl).trans ?_
  rw [← integral_finsetSum s hi]
  apply integral_mono (integrable_finsetSum s hi) hf
  intro y
  change ∑ i ∈ s, g i y ≤ f y
  by_cases he : ∃ x ∈ s, y ∈ ball x r
  · obtain ⟨x,hx,hy⟩ := he
    rw [sum_eq_single_of_mem x hx, show g x y = B from Set.indicator_of_mem hy _]
    · exact hw x hx y hy
    intro w hw hn
    apply Set.indicator_of_notMem
    intro hw'
    have ha := dist_triangle w y x
    rw [dist_comm w y] at ha
    linarith [hd w hw x hx hn, mem_ball.mp hy, mem_ball.mp hw']
  push Not at he
  rw [sum_eq_zero (fun x hx => show g x y = 0 from Set.indicator_of_notMem (he x hx) _)]
  exact hp y

variable {ι : Type*} {l : Filter ι} {W : ι → X → ℝ}

lemma mass_infinite {M : Set X} (hm : M.Infinite) {r B : ι → ℝ} {b : ℝ}
    (hr : Tendsto r l (𝓝 0)) (hb : 0 < b)
    (hp : ∀ᶠ t in l, ∀ y, 0 ≤ W t y) (hi : ∀ᶠ t in l, Integrable (W t) μ)
    (hl : ∀ x ∈ M, ∀ᶠ t in l,
      b ≤ μ.real (ball x (r t)) * B t ∧ ∀ y ∈ ball x (r t), B t ≤ W t y) :
    Tendsto (fun t => ∫ y, W t y ∂μ) l atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (a / b)
  obtain ⟨s,hs,he⟩ := hm.exists_subset_card_eq n
  have hd : ∀ᶠ t in l, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r t < dist x y := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro x _
    apply (eventually_all_finite s.finite_toSet).mpr
    intro y _
    by_cases h : x = y
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have ht := hr.const_mul 2
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds (dist_pos.mpr h))).mono fun _ ht _ => ht
  have ha := (eventually_all_finite s.finite_toSet).mpr fun x hx => hl x (hs hx)
  filter_upwards [hd,hp,hi,ha] with t ht hp' hi' hl'
  have h := disjoint_sum hi' hp' ht (fun x hx => (hl' x hx).1) (fun x hx => (hl' x hx).2)
  rw [he] at h
  exact ((div_lt_iff₀ hb).mp hn).le.trans h
end
end PolarHeat.Bridge
