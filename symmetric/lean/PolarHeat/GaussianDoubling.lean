/-
Propagation of a capped Gaussian upper bound to the diameter by the semigroup identity.
-/
import PolarHeat.ClassicalSemigroup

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

open Real Metric

def Capped (K : ℝ → X → X → ℝ) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y,
    |K t x y| ≤ exp ((ε - min (dist x y ^ 2) R) / (4*t))

variable {R : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma cap_triangle (hR : 0 < R) (x y z : X) :
    min (dist x y ^ 2) (2*R) ≤ 2 * (min (dist x z ^ 2) R + min (dist z y ^ 2) R) := by
  rcases le_total (dist x z ^ 2) R with h|h
  · rw [min_eq_left h]
    rcases le_total (dist z y ^ 2) R with h'|h'
    · rw [min_eq_left h']
      refine (min_le_left _ _).trans ?_
      nlinarith [pow_le_pow_left₀ dist_nonneg (dist_triangle x z y) 2,
        sq_nonneg (dist x z - dist z y)]
    rw [min_eq_right h']
    exact (min_le_right _ _).trans (by nlinarith [sq_nonneg (dist x z)])
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (by linarith [le_min (sq_nonneg (dist z y)) hR.le])

theorem Capped.double (h : Capped K R) (hR : 0 < R) (k : HeatKernel E μ K) :
    Capped K (2*R) := by
  haveI := k.volume.1
  intro ε he
  have hh : Tendsto (fun t : ℝ => t/2) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).div_const 2
    filter_upwards [self_mem_nhdsWithin] with t ht using half_pos (show 0 < t from ht)
  filter_upwards [hh.eventually (h (ε/4) (by positivity)),self_mem_nhdsWithin] with t hp ht x y
  change 0 < t at ht
  have hs := half_pos ht
  have hl := k.law hs hs x y
  rw [add_halves] at hl
  rw [hl,← Real.norm_eq_abs]
  have hb (z : X) : ‖K (t/2) x z * K (t/2) z y‖ ≤
      exp ((ε - min (dist x y ^ 2) (2*R)) / (4*t)) := by
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul (hp x z) (hp z y) (abs_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    field_simp
    linarith [cap_triangle hR x y z]
  simpa using! norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun z => K (t/2) x z * K (t/2) z y) (ae_of_all μ hb)

theorem Capped.global (h : Capped K R) (hR : 0 < R) (k : HeatKernel E μ K)
    (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y, |K t x y| ≤ exp ((ε - dist x y ^ 2) / (4*t)) := by
  have hp (n : ℕ) : Capped K (2^n * R) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact ih.double (by positivity) k
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((diam (Set.univ : Set X)) ^ 2 / R)
    (show (1:ℝ) < 2 by norm_num)
  filter_upwards [hp n ε he] with t ht x y
  have hd : dist x y ≤ diam (Set.univ : Set X) :=
    dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  simpa only [min_eq_left ((pow_le_pow_left₀ dist_nonneg hd 2).trans
    (div_lt_iff₀ hR |>.mp hn).le)] using ht x y
end
end PolarHeat.Riemann
