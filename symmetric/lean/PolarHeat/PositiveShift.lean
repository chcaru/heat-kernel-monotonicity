/-
A smooth change of time, entirely in positive times, agreeing with translation for nonnegative arguments.
-/
import PolarHeat.PolarOrder
import PolarHeat.SecondRules
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

def shiftTime (δ s : ℝ) := δ + s * smoothTransition ((s+δ)/δ)

lemma shiftTime_pos {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : 0 < shiftTime δ s := by
  unfold shiftTime
  rcases le_or_gt (s+δ) 0 with h|h
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hδ.le),mul_zero,add_zero]
    exact hδ
  rcases le_total s 0 with hs|hs
  · linarith [mul_le_mul_of_nonpos_left (smoothTransition.le_one ((s+δ)/δ)) hs]
  exact add_pos_of_pos_of_nonneg hδ (mul_nonneg hs (smoothTransition.nonneg _))

lemma shiftTime_eq {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) : shiftTime δ s = δ + s := by
  rw [shiftTime,smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith)),mul_one]

lemma shiftTime_deriv {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) :
    HasDerivAt (shiftTime δ) 1 s := by
  refine ((hasDerivAt_id' s).const_add δ).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with u hu
  exact shiftTime_eq hδ (le_of_lt hu)

lemma shiftTime_smooth (δ : ℝ) : ContDiff ℝ ∞ (shiftTime δ) :=
  contDiff_const.add (contDiff_id.mul
    (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)))

variable {G : ℝ → V → ℝ} {δ : ℝ}

def shifted (G : ℝ → V → ℝ) (δ : ℝ) : Field V :=
  fun z => G (shiftTime δ z.1) z.2

omit [FiniteDimensional ℝ V] in
lemma smooth_shift (h : ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1}) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (shifted G δ) :=
  h.comp_contDiff (f := fun z : ℝ × V => (shiftTime δ z.1,z.2))
    (((shiftTime_smooth _).comp contDiff_fst).prodMk contDiff_snd)
    (fun _ => shiftTime_pos hδ _)
end
end PolarHeat.PDE
