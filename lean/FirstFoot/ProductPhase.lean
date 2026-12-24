/-
The boundary integral is exactly the sum of the unwrapped arguments
of the factors in the canonical product after removing one monomial.
-/
import FirstFoot.PhaseAtom
import FirstFoot.Odds

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open MeasureTheory Set
open scoped Interval

open Circle

def angleTerm (X : ℤ → ℝ) (c θ : ℝ) (i : ℤ) :=
  atom θ (c-X i) - (if i ≤ 0 then θ else 0)

theorem angleTerm_neg {i : ℤ} (hi : i ≤ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (X : ℤ → ℝ) (c : ℝ) : angleTerm X c θ i = -atom θ (X i-c) := by
  rw [angleTerm,if_pos hi,← neg_sub c (X i)]
  linarith only [Atom.refl hθ (c-X i)]

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ} {θ : ℝ}

namespace OrderedLift

theorem summable_phase (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ)
    (hθ : θ ∈ Set.Ioo 0 π) : Summable (angleTerm X c θ) := by
  have hpos (y : ℝ) : 0 < atom θ y := sub_pos.mpr (arctan_lt_pi_div_two _)
  refine Summable.of_norm_bounded ((hr.summable_odds ht c).mul_left (2/(1+cos θ))) ?_
  intro i
  rw [Real.norm_eq_abs,odds]
  split
  next hi =>
    rw [angleTerm_neg hi hθ,abs_neg,abs_of_pos (hpos _)]
    exact Atom.bound hθ _
  next hi =>
    rw [angleTerm,if_neg hi,sub_zero,abs_of_pos (hpos _)]
    exact Atom.bound hθ _

theorem phase_sum (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) (hθ : θ ∈ Set.Ioo 0 π) :
    HasSum (angleTerm X c θ) (centeredPhase X c θ) := by
  let f := fun y => sin θ/2*k (cos θ) y
  have hs := (hr.summable_phase ht c hθ).hasSum
  have hc := valid_cos (Set.Ioo_subset_Ico_self hθ)
  have hi (i : ℤ) : IntervalIntegrable f volume (X i-c) (c-X (1-i)) := by
    have hf : Continuous f :=
      continuous_const.mul (continuous_const.div (continuous_cosh.add continuous_const)
        (fun y => (hc.denom y).ne'))
    exact hf.intervalIntegrable _ _
  have he := hs.add ((reverseLabel 1).hasSum_iff.mpr hs)
  have hi' {L : ℝ} := Count.integral (L := L) (X := X) (k := 1) (c := c) (f := f)
    (fun y => (mul_pos (half_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)) (hc.pos y)).le) hi
  have he' : (∫ t, f t*count X 1 c t) =
      (∑' i, angleTerm X c θ i) + (∑' i, angleTerm X c θ i) := by
    refine (hi' (he.congr_fun fun i => ?_)).2
    change (∫ t in X i-c..c-X (1-i), f t) = angleTerm X c θ i + angleTerm X c θ (1-i)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => Atom.deriv hθ t) (hi i), ← neg_sub c (X i)]
    unfold angleTerm
    split_ifs <;> first | omega | linarith only [Atom.refl hθ (c-X i)]
  unfold f at he'
  simp only [mul_assoc,integral_const_mul] at he'
  have heq : centeredPhase X c θ = ∑' i, angleTerm X c θ i := by
    unfold centeredPhase
    linarith only [he']
  rw [heq]
  exact hs

theorem phase_strict (hr : OrderedLift n T X) (ht : 0 < T) (hθ : θ ∈ Set.Ioo 0 π) :
    StrictMono (fun c => centeredPhase X c θ) := by
  intro c d h
  have hm (i : ℤ) : angleTerm X c θ i < angleTerm X d θ i :=
    sub_lt_sub_right (Atom.strict hθ (sub_lt_sub_right h _)) _
  change centeredPhase X c θ < centeredPhase X d θ
  rw [← (hr.phase_sum ht c hθ).tsum_eq,← (hr.phase_sum ht d hθ).tsum_eq]
  exact Summable.tsum_lt_tsum (fun i => (hm i).le) (hm 0)
    (hr.summable_phase ht c hθ) (hr.summable_phase ht d hθ)

theorem phase_zero (hr : OrderedLift n T X) (ht : 0 < T)
    (hx : ∀ i, X (-1-i) = -X i) (hθ : θ ∈ Set.Ioo 0 π) : centeredPhase X 0 θ = -θ := by
  have hs := hr.phase_sum ht 0 hθ
  have he := hs.add ((reverseLabel (-1)).hasSum_iff.mpr hs)
  have hq := (hasSum_ite_eq (0:ℤ) (-θ)).add (hasSum_ite_eq (-1:ℤ) (-θ))
  have hv : centeredPhase X 0 θ + centeredPhase X 0 θ = -θ + -θ := by
    refine he.unique (hq.congr_fun fun i => ?_)
    change angleTerm X 0 θ i + angleTerm X 0 θ (-1-i) = _
    simp only [angleTerm,zero_sub,hx,neg_neg]
    split_ifs <;> first | omega | linarith only [Atom.refl hθ (X i)]
  linarith only [hv]

end OrderedLift

end
end HeatKernel.FirstFoot
