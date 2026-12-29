/-
The reciprocal basis and the frequencies of the torus. No
orthogonality of the chosen basis is assumed.
-/
import PolarHeat.Theta
import Mathlib.Analysis.Fourier.AddCircleMulti

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Module MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)

abbrev periods := Submodule.span ℤ (Set.range b)

def reciprocal : Basis ι ℝ V :=
  b.dualBasis.map (LinearMap.toContinuousLinearMap.trans
    (InnerProductSpace.toDual ℝ V).symm.toLinearEquiv)

def frequency (n : ι → ℤ) : V := (reciprocal b).equivFun.symm (fun i => (n i : ℝ))

lemma dual_inner (i : ι) (x : V) : ⟪reciprocal b i, x⟫ = b.repr x i := by
  rw [reciprocal, Basis.map_apply]
  change ⟪(InnerProductSpace.toDual ℝ V).symm ((b.dualBasis i).toContinuousLinearMap), x⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]
  exact b.dualBasis_apply i x

lemma frequency_inner (n : ι → ℤ) (x : V) :
    ⟪frequency b n, x⟫ = ∑ i, (n i : ℝ) * (b.repr x i) := by
  simp only [frequency, Basis.equivFun_symm_apply, sum_inner, real_inner_smul_left, dual_inner]

lemma frequency_mem (n : ι → ℤ) : frequency b n ∈ periods (reciprocal b) := by
  rw [periods, Basis.mem_span_iff_repr_mem]
  intro i
  refine ⟨n i, ?_⟩
  have e := congrFun ((reciprocal b).equivFun.apply_symm_apply (fun j => (n j : ℝ))) i
  exact e.symm

def freq (n : ι → ℤ) : periods (reciprocal b) := ⟨frequency b n, frequency_mem b n⟩

lemma freq_injective : Function.Injective (freq b) := by
  intro m n he
  have h : frequency b m = frequency b n := congrArg Subtype.val he
  unfold frequency at h
  have e := (reciprocal b).equivFun.symm.injective h
  exact funext fun i => Int.cast_injective (congrFun e i)

lemma freq_moments (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable (fun n => ‖frequency b n‖ ^ k * exp (-s * ‖frequency b n‖ ^ 2)) := by
  simpa only [zero_sub, norm_neg, freq, Function.comp_apply] using!
    (moments (periods (reciprocal b)) 0 k hs).comp_injective (freq_injective b)

lemma freq_sum {s : ℝ} (hs : 0 < s) :
    Summable (fun n => exp (-s * ‖frequency b n‖ ^ 2)) := by simpa using freq_moments b 0 hs
end
end PolarHeat
