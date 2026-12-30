/-
Retain all rates up to a cutoff and identify the exact remainder as a spectrum.
-/
import PolarHeat.FirstVariation

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Spectrum
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} (D : Spectrum V ι) {r s t : ℝ} {x v : V}

def low (r : ℝ) : Finset ι := (D.finite r).toFinset

def retained (r t : ℝ) (x : V) : ℝ :=
  ∑ i ∈ D.low r, D.mode x i * exp (-D.rate i * t)

/-- All the terms after the last retained exponential, with entire tied levels retained. -/
def high (r : ℝ) : Spectrum V (↥((D.low r : Set ι)ᶜ : Set ι)) where
  rate i := D.rate i
  freq i := D.freq i
  coeff i := D.coeff i
  energy i := D.energy i
  finite r := (D.finite r).preimage (Set.injOn_of_injective Subtype.val_injective)
  trace t ht := (D.trace t ht).subtype _

omit [InnerProductSpace ℝ V] in
lemma high_gt (r : ℝ) (i : ↥((D.low r : Set ι)ᶜ : Set ι)) : r < (D.high r).rate i := by
  exact lt_of_not_ge (fun h => i.property ((D.finite r).mem_toFinset.mpr h))

variable [FiniteDimensional ℝ V]

theorem remainder (r : ℝ) (ht : 0 < t) :
    D.profile t - D.retained r t = (D.high r).profile t := by
  funext x
  rw [Pi.sub_apply,D.value ht,(D.high r).value ht,sub_eq_iff_eq_add',HeatSeries.value]
  exact ((D.series x).summable t ht).sum_add_tsum_compl (s := D.low r) |>.symm

end
end PolarHeat.Spectrum
