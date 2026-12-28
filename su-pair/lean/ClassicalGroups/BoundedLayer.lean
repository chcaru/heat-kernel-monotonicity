/-
Uniform Taylor data on the scale D ≤ H/m, including the transition window.
-/
import ClassicalGroups.LogJets

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
structure Data (m : ℕ) (T z H C : ℝ) : Prop extends Domain m T z where
  posH : 1 ≤ H
  posC : 1 ≤ C
  wide : H/m ≤ 1/64
  second : ∀ D ∈ Set.Icc 0 (H/m),
    |iteratedDeriv 2 (profileLog m T) D-predicted m z| ≤ C*delta m z
  third : ∀ D ∈ Set.Icc 0 (H/m), |iteratedDeriv 3 (profileLog m T) D| ≤ C

theorem jet_cost (W : Domain m T z) (hB : 0 < B) (hh : 1 ≤ H)
    (hD : D ∈ Set.Icc 0 (H/m)) :
    m*(B*D^2)+cauchy 3*D+cauchy 2*delta m z ≤
      (24*(B*H^2+cauchy 3*H)+cauchy 2)*delta m z ∧
    m*(B*D)+2*cauchy 3 ≤ B*H+2*cauchy 3 := by
  have hm := W.rank
  have hp : 0 < (m:ℝ) := by positivity
  have hd := (le_div_iff₀ hp).mp hD.2
  have he := mul_le_mul_of_nonneg_left hd hB.le
  constructor
  · have hc := cauchy_pos 3
    have hH : 0 < H := by linarith
    have h₁ := mul_le_mul_of_nonneg_left (delta_lower W.toScale)
      (show 0 ≤ B*H^2+cauchy 3*H by positivity)
    have h₂ : m*(B*D^2)+cauchy 3*D ≤ (B*H^2+cauchy 3*H)*(1/m) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hd hc.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hD.1 hp.le) hd 2) hB.le]
    linarith only [h₁,h₂]
  linarith only [he]

theorem bounded (hh : 1 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ z : ℝ, 4+eta m ≤ z → z ≤ 12 →
      Data m (m*z/2) z H C := by
  obtain ⟨B,hB,hb⟩ := fourth_bound
  let C := max 1 (max (24*(B*H^2+cauchy 3*H)+cauchy 2) (B*H+2*cauchy 3))
  refine ⟨C,le_max_left _ _,?_⟩
  filter_upwards [eventually_all,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (64*H))] with m hu hw
  intro z hl hr
  have W := hu z hl hr
  have hm := W.rank
  have hw' : (64:ℝ)*H ≤ m := hw
  have hd : H/m ≤ 1/64 := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨W,hh,le_max_left _ _,hd,?_,?_⟩
  · intro D hD
    exact (jet_estimates W hB hb (Set.Icc_subset_Icc_right hd hD)).1.trans
      ((jet_cost W hB hh hD).1.trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_left _ _)) (delta_positive W.toScale).le))
  intro D hD
  exact (jet_estimates W hB hb (Set.Icc_subset_Icc_right hd hD)).2.trans
    ((jet_cost W hB hh hD).2.trans (le_max_of_le_right (le_max_right _ _)))
end
end HeatKernel.FirstFoot.Layer
