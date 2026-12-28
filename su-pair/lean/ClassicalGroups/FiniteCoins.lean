/-
The two tails are almost surely zero from some index on, and the infinite sum realizes the exact winding law.
-/
import ClassicalGroups.Coins
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open IntegerLaw RayCount MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {T t : ℝ}

def total (sample : Space) := ∑' i : ℕ, (sample (i,true) - sample (i,false))

theorem total_measurable : Measurable total :=
  Measurable.tsum pair_measurable

namespace Row

variable (R : Row n T)

theorem success (i : Index) :
    R.μ.real {x | x i = 1} = R.α i.1 / (1+R.α i.1) := by
  change R.μ.real (bitAt i ⁻¹' {1}) = _
  rw [R.bit_law i 1]
  simp [coin,bern,bit]

theorem failure (i : Index) :
    R.μ.real {x | x i = 0} = 1 / (1+R.α i.1) := by
  change R.μ.real (bitAt i ⁻¹' {0}) = _
  rw [R.bit_law i 0]
  simp [coin,bern,bit]

theorem finitely_many (b : Bool) :
    ∀ᵐ x ∂ R.μ, ∀ᶠ k : ℕ in atTop, x (k,b) = 0 := by
  let S := fun k : ℕ => bitAt (k,b) ⁻¹' {(0:ℤ)}
  have he : ∀ k, R.μ (S k)ᶜ ≤ ENNReal.ofReal (R.α k) := by
    intro k
    rw [← ENNReal.ofReal_toReal (measure_ne_top R.μ (S k)ᶜ)]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_def,measureReal_compl
      (bit_measurable (k,b) (measurableSet_singleton (0:ℤ))),probReal_univ]
    have eq : R.μ.real (S k) = 1/(1+R.α k) := R.failure (k,b)
    rw [eq]
    have hp := (R.alpha_range k).1
    field_simp
    nlinarith
  have h := ae_eventually_notMem (μ := R.μ) (s := fun k => (S k)ᶜ)
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum he) R.alpha_sum.tsum_ofReal_lt_top).ne
  simpa [S,bitAt] using h

theorem stable : ∀ᵐ x ∂ R.μ, ∀ᶠ k : ℕ in atTop, subtotal k x = total x := by
  filter_upwards [R.finitely_many true,R.finitely_many false] with x h1 h2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h1.and h2)
  filter_upwards [eventually_ge_atTop N] with k hk
  symm
  change (∑' i, pairAt i x) = _
  apply tsum_eq_sum
  intro i hi
  have hh := hN i (by rw [mem_range] at hi; omega)
  simp [pairAt,bitAt,hh]

theorem total_law : Realizes R.μ total R.law := by
  intro j
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (atTop : Filter ℕ) (μ := R.μ)
    (total_measurable (measurableSet_singleton j))
    (fun i => subtotal_measurable i (measurableSet_singleton j))
    (by filter_upwards [R.stable] with x hx
        filter_upwards [hx] with i hi
        simp [hi])
  have h' := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h
  refine tendsto_nhds_unique h' ?_
  exact ((R.tails.active 0).conv.entries j).congr' (Eventually.of_forall
    (fun k => (R.subtotal_law k j).symm))

end Row


theorem law_summable {U : ℤ → ℝ} (h : Tails U) {w : ℂ} (hw : w ≠ 0) :
    Summable (fun k : ℤ => ((h.law 0).mass k:ℂ)*w^k) := by
  refine (Contour.term_sum (Sampling.law_rapid h 0) 0 (Complex.log w)).summable.congr fun k => ?_
  rw [Contour.term,Complex.ofReal_zero,sub_zero,Complex.exp_int_mul,Complex.exp_log hw]

theorem bernoulli (hn : 0 < n) (ht : 0 < t) :
    ∃ (P : Measure Space) (α : ℕ → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun bitAt P ∧
      Summable α ∧ (∀ j, α j ∈ Set.Ioo (0:ℝ) 1) ∧
      (∀ i : Index, P.real {x | x i = 1} = α i.1/(1+α i.1) ∧
        P.real {x | x i = 0} = 1/(1+α i.1)) ∧
      (∀ᵐ x ∂ P, ∀ᶠ j : ℕ in atTop, x (j,true) = 0 ∧ x (j,false) = 0) ∧
      ∀ w : ℂ, w ≠ 0 →
        HasSum (fun j : ℤ => (P.real {x | total x = j}:ℂ) * w^j) (G n t w / G n t 1) ∧
        HasProd (fun j => twoBits w (α j)) (G n t w / G n t 1) := by
  obtain ⟨R⟩ := exists_row hn (show 0 < π^2/t by positivity)
  refine ⟨R.μ,R.α,R.probability,R.independent,R.alpha_sum,R.alpha_range,
    fun i => ⟨R.success i,R.failure i⟩,?_,fun w hw => ⟨?_,product_formula R ht rfl hw⟩⟩
  · filter_upwards [R.finitely_many true,R.finitely_many false] with x h1 h2
    exact h1.and h2
  rw [R.multiplicative ht rfl hw,mul_div_cancel_right₀ _ (R.unit_ne ht rfl)]
  refine (law_summable R.tails hw).hasSum.congr_fun fun j => ?_
  have h : R.μ.real {x | total x = j} = R.law.mass j := R.total_law j
  rw [h]
  rfl
end
end HeatKernel.FirstFoot.Winding
