/-
Move a series of single-image integrals under one integral, then fold.
Only the unweighted coefficient formula for each label is needed.
-/
import FirstFoot.CircleFold
import FirstFoot.WeightMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open MeasureTheory

variable {n : ℕ} {T : ℝ} {X d : ℤ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x θ : Ω → ℝ}

/-- A positive representation of the coefficients. The parameter space
may be any measure space. The angle condition is only almost everywhere. -/
structure ArcWeights (X d : ℤ → ℝ) (μ : Measure Ω) (x θ : Ω → ℝ) : Prop where
  angle : ∀ᵐ z ∂μ, θ z ∈ Set.Ico 0 π
  integrable : ∀ i, Integrable (fun z => Circle.k (cos (θ z)) (X i-x z)) μ
  value : ∀ i, ∫ z, Circle.k (cos (θ z)) (X i-x z) ∂μ = d i

theorem ArcWeights.nonneg (ha : ArcWeights X d μ x θ) (i : ℤ) : 0 ≤ d i := by
  rw [← ha.value]
  exact integral_nonneg_of_ae (ha.angle.mono fun z hθ => ((Circle.valid_cos hθ).pos _).le)

theorem ArcWeights.fold (ha : ArcWeights X d μ x θ) (hr : PeriodRow n T X)
    (hd : Summable d) (b : ℕ → ℝ) :
    HasSum (fun i : ℤ => d i * b (i%n).toNat)
      (∫ z, ∑ i ∈ range n, Circle.K T (cos (θ z)) (X i-x z) * b i ∂μ) := by
  have hn : 0 < n := by have := hr.degree; omega
  let f := fun (i : ℤ) (z : Ω) => Circle.k (cos (θ z)) (X i-x z) * b (i%n).toNat
  have hfi (i : ℤ) : Integrable (f i) μ := (ha.integrable i).mul_const _
  have hfn (i : ℤ) : ∫ z, ‖f i z‖ ∂μ = d i * |b (i%n).toNat| := by
    rw [← ha.value, ← integral_mul_const]
    refine integral_congr_ae (ha.angle.mono fun z hθ => ?_)
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos ((Circle.valid_cos hθ).pos _)]
  have hs : Summable fun i => ∫ z, ‖f i z‖ ∂μ := by
    obtain ⟨k,_,hk⟩ := exists_max_image (range n) (fun j => |b j|) (nonempty_range_iff.mpr hn.ne')
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun z => norm_nonneg (f i z))
      ?_ (hd.mul_right |b k|)
    intro i
    rw [hfn]
    refine mul_le_mul_of_nonneg_left (hk _ (mem_range.mpr ?_)) (ha.nonneg i)
    have h := Int.emod_lt_of_pos i (show 0 < (n:ℤ) by omega)
    omega
  have h := hasSum_integral_of_summable_integral_norm hfi hs
  have he : ∫ z, (∑' i, f i z) ∂μ =
      ∫ z, ∑ i ∈ range n, Circle.K T (cos (θ z)) (X i-x z) * b i ∂μ :=
    integral_congr_ae (ha.angle.mono fun z hθ => hr.circle_sum (Circle.valid_cos hθ) (x z) b)
  rw [he] at h
  refine h.congr_fun fun i => ?_
  unfold f
  rw [integral_mul_const, ha.value]

end
end HeatKernel.FirstFoot
