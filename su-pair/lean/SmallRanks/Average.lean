/-
The same dichotomy holds for every convergent positive time mixture,
including finite measures and all positive powers of the inverse.
-/
import SmallRanks.Punctured
import SmallRanks.Centering
import CommonRay.Fractional

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay MetricHeat MeasureTheory

variable {n d : ℕ} {B : Fin d → Mat n} {h : Axes B} {f g : SU n → ℝ}
variable {ν : Measure ℝ} {ρ : ℝ → ℝ} {β : ℝ}

theorem Classification.affine (hf : Classification h f) {A c : ℝ} (ha : 0 < A)
    (he : ∀ x, x ≠ 1 → g x = A*f x + c) : Classification h g :=
  classify (fun hs a => ((hf.1 a).2.mpr hs).affine ha he) (fun hl => (hf.2 hl).affine ha he)

theorem small_mixture (hn : 2 ≤ n) (hs : n ≤ 3) (h : Axes B)
    (hν : Admissible n ν) (a : SU n) : StrictOff h a (mixture ν) := by
  intro R hR γ h0 hg r hr s hs' hrs
  have h₁ := mixture_integrable hn hν (hg.away h0 hr)
  have h₂ := mixture_integrable hn hν (hg.away h0 hs')
  dsimp only [mixture]
  apply sub_neg.mp
  rw [← integral_sub h₂ h₁]
  refine negative_mean hν.nonzero (h₂.sub h₁) (hν.support.mono fun t ht => ?_)
  rw [sub_sub_sub_cancel_right]
  exact sub_neg.mpr (strict hn hs ht h a hR h0 hg ⟨hr.1.le,hr.2⟩ ⟨hs'.1.le,hs'.2⟩ hrs)

theorem classify_mixture (hn : 2 ≤ n) (h : Axes B) (hν : Admissible n ν) :
    Classification h (mixture ν) :=
  classify (fun hs => small_mixture hn hs h hν) (fun hl => CommonRay.positive hl h hν)

theorem classify_centered (hn : 2 ≤ n) (h : Axes B) (hi : Centering n ν ρ) :
    Classification h (renormalized ν ρ) :=
  (classify_mixture hn h hi.1).affine (c := ∫ t, CommonRay.offset 1 t - ρ t ∂ν)
    zero_lt_one (fun _ hx => by rw [one_mul]; exact (hi.formula hn hx).2)

theorem classify_local (hn : 2 ≤ n) (h : Axes B) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t)
    (hi : LocalTest n ν ρ) : OffPole n ν ρ ∧ Classification h (renormalized ν ρ) :=
  let hc := hi.centering hn hne hp
  ⟨hc.offPole hn,classify_centered hn h hc⟩

theorem classify_power (hn : 2 ≤ n) (h : Axes B) (hb : 0 < β) :
    Classification h (potential β) :=
  (classify_mixture hn h (power_admissible hn hb)).affine
    (c := -((Gamma β)⁻¹ * ∫ t, 1 - CommonRay.offset 1 t ∂powerLaw β))
    (inv_pos.mpr (Gamma_pos_of_pos hb)) (fun _ hg => (potential_eq hn hb hg).trans (sub_eq_add_neg _ _))

theorem classify_finite (hn : 2 ≤ n) (h : Axes B) [IsFiniteMeasure ν] (hne : ν ≠ 0)
    (hp : ∀ᵐ t ∂ν, 0 < t) : Classification h (fun g => ∫ t, density t g ∂ν) := by
  have ha := (finite_admissible hn hne hp).1
  have hi : Integrable (CommonRay.offset 1) ν := by
    refine (integrable_const (μ := ν) (1:ℝ)).mono'
      (offset_measurable _).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [CommonRay.offset]
    split <;> simp
  have hc : Centering n ν (fun _ => 0) := ⟨ha, by simpa only [sub_zero] using hi⟩
  have he : renormalized ν (fun _ => 0) = (fun g : SU n => ∫ t, density t g ∂ν) := by
    funext g
    simp only [renormalized,sub_zero]
  rw [← he]
  exact classify_centered hn h hc

end
end HeatKernel.FirstFoot.SmallRanks
