/-
Relative error with an exponentially small additive term from the cutoff.
-/
import PolarHeat.LocalTrial
import PolarHeat.PowerBarrier

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable [BorelSpace X]

variable {p : X} {m : ℝ}

open Real Metric

variable {R d C : ℝ}

variable {n : ℕ}

namespace LocalTrial
variable (h : LocalTrial E p u f d R C n) (k : HeatKernel E μ K)
    (a : Initial μ K u (fun t x => K t x p * m))
include h k a

omit [BorelSpace X] in
theorem comparison :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, |u t x - K t x p * m| ≤
      t^(n+1) * u t x + t * exp (-R/(4*t)) := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.bound.and h.error)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with t ht x
  have hh (s : ℝ) (hs : s ∈ Set.Ioo 0 t) := hd
    (show s ∈ Set.Ioo (0:ℝ) δ from ⟨hs.1,hs.2.trans (lt_min_iff.mp ht.2).1⟩)
  refine h.power a h.toTrial a k ht.1 (lt_min_iff.mp ht.2).2.le n
    (fun _ hs y => ((hh _ hs).1 y).1) ?_
  intro s hs
  have hl := sub_nonneg.mpr hs.2.le
  have hp := h.time hs.1
  have hr := h.force hs.1
  have he : exp (-R/(4*s)) ≤ exp (-R/(4*t)) := by
    rw [exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left h.gap.le (by have := hs.1; positivity)
      (by linarith [hs.2])
  have hf (y : X) : |f s y| + |f s y| ≤ s^n * u s y + exp (-R/(4*t)) := by
    rw [← two_mul]
    exact ((hh s hs).2 y).2.trans (by gcongr)
  have hm := action_mono k (a := fun y => |f s y| + |f s y|)
    (d := fun y => s^n * u s y + exp (-R/(4*t))) (hr.abs.add hr.abs)
    ((continuous_const.mul hp).add continuous_const) hf hl x
  rw [action_plus k hr.abs hr.abs hl,action_plus k (a := fun y => s^n*u s y)
    (d := fun _ => exp (-R/(4*t))) (continuous_const.mul hp) continuous_const hl,
    action_smul k hp _ hl,action_const k _ hl] at hm
  exact (add_le_add (action_abs k hr hl x) (action_abs k hr hl x)).trans hm
end LocalTrial
end
end PolarHeat.Riemann
