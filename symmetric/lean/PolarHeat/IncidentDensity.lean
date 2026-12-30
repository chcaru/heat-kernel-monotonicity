/-
Local half-density after dividing out the homogeneous incident factors.
-/
import PolarHeat.IncidentOperator

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

def logPart (q x a : V) :=
  if inc q a then log (sinc (π * ⟪a,x⟫))
  else log (sin (π * ⟪a,q+x⟫) / Real.pi)

def logWall (R : ι → Factor V) (q x : V) :=
  ∑ i, (R i).m / 2 * logPart q x (R i).a

lemma logPart_near (q a : V) :
    ∀ᶠ z in 𝓝 (0:V), ContDiffAt ℝ ∞ (fun x => logPart q x a) z := by
  have hd : ContDiff ℝ ∞ (fun z => ⟪a,z⟫) := (innerSL ℝ a).contDiff
  unfold logPart
  by_cases h : inc q a
  · simp only [if_pos h]
    have hc : ContDiff ℝ ∞ (fun z : V => sinc (π * ⟪a,z⟫)) :=
      sinc_smooth.comp (contDiff_const.mul hd)
    filter_upwards [hc.continuous.continuousAt.eventually_ne (x := 0) (y := 0)
      (by simp)] with z hz
    exact hc.contDiffAt.log hz
  simp only [if_neg h]
  have hc : ContDiff ℝ ∞ (fun z : V => sin (π * ⟪a,q+z⟫) / Real.pi) :=
    ((contDiff_const.mul (hd.comp (contDiff_const.add contDiff_id))).sin).div_const _
  have hn : sin (π * ⟪a,q+(0:V)⟫) / Real.pi ≠ 0 := by
    rw [add_zero]
    exact div_ne_zero h pi_ne_zero
  filter_upwards [hc.continuous.continuousAt.eventually_ne hn] with z hz
  exact hc.contDiffAt.log hz

lemma logWall_near (R : ι → Factor V) (q : V) :
    ∀ᶠ z in 𝓝 (0:V), ContDiffAt ℝ ∞ (logWall R q) z := by
  filter_upwards [eventually_all.mpr (fun i => logPart_near q (R i).a)] with z hz
  exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (hz i)

lemma logWall_move (h : CentralForm R L) {A : V ≃ₗᵢ[ℝ] V}
    (hp : q - A q ∈ L) (hm : Permutes R A) (x : V) :
    logWall R q (A x) = logWall R q x := by
  obtain ⟨e,he⟩ := hm
  unfold logWall
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  rw [← (he i).1,logPart,logPart]
  by_cases hi : inc q (R i).a
  · rw [if_pos hi,if_pos ((move_inc h hp (he i)).mpr hi),← A.inner_map_map (R i).a x]
    rcases (he i).2 with ht|ht <;> simp [ht]
  rw [if_neg hi,if_neg (mt (move_inc h hp (he i)).mp hi),← log_abs,abs_div,
    move_sine h hp (he i),← abs_div,log_abs]
end
end PolarHeat.Stratum
