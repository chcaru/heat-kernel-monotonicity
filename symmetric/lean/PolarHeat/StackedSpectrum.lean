/-
Regrouping a family of finite level spectra as a single expansion.
-/
import PolarHeat.SpectralBand
import PolarHeat.SpectralRays

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

structure Bands (V ι : Type) [NormedAddCommGroup V] where
  level : ι → Band V
  finite : ∀ b, {i | (level i).rate ≤ b}.Finite
  trace : ∀ t, 0 < t → Summable fun i => (level i).mass * exp (-(level i).rate * t)

namespace Bands

variable (B : Bands V ι)

abbrev Index := (i : ι) × ↥(B.level i).modes

def freq (p : B.Index) := (B.level p.1).w p.2
def weight (p : B.Index) := (B.level p.1).c p.2
def rate (p : B.Index) := (B.level p.1).rate

omit [InnerProductSpace ℝ V]

lemma finite_index (b : ℝ) : {p | B.rate p ≤ b}.Finite := by
  have hh := (B.finite b).biUnion (t := fun i =>
    Set.range (fun j : (B.level i).modes => (⟨i,j⟩ : B.Index))) (fun _ _ => Set.finite_range _)
  exact hh.subset fun p hp => Set.mem_iUnion₂.mpr ⟨p.1,hp,p.2,rfl⟩

lemma weight_nonneg (p : B.Index) : 0 ≤ B.weight p := (B.level p.1).positive _

lemma absolute (ht : 0 < t) :
    Summable fun p => ‖(B.weight p : ℂ)‖ * exp (-B.rate p * t) := by
  simp only [Complex.norm_real,Real.norm_of_nonneg (B.weight_nonneg _)]
  apply (summable_sigma_of_nonneg
    (fun p => mul_nonneg (B.weight_nonneg p) (exp_pos _).le)).mpr
  refine ⟨fun i => (hasSum_fintype _).summable,(B.trace t ht).congr ?_⟩
  intro i
  simp only [weight,rate,tsum_fintype,← sum_mul,sum_coe_sort,Band.mass]

def spectrum : Spectrum V B.Index :=
  ⟨B.rate,B.freq,fun p => B.weight p,fun p => (B.level p.1).bound _,
    B.finite_index,fun _ => B.absolute⟩

lemma positive : B.spectrum.Positive :=
  ⟨fun _ => rfl,fun p => B.weight_nonneg p⟩

end Bands

namespace Bands

variable [FiniteDimensional ℝ V] (B : Bands V ι)

theorem value (ht : 0 < t) (x : V) :
    B.spectrum.profile t x =
    ∑' i, (B.level i).value x * exp (-(B.level i).rate * t) := by
  rw [B.spectrum.value ht, HeatSeries.value,
    ((B.spectrum.series x).summable t ht).tsum_sigma]
  refine tsum_congr fun i => ?_
  change ∑' j : (B.level i).modes, B.spectrum.mode x ⟨i,j⟩ *
    exp (-(B.level i).rate * t) = _
  simp only [B.positive.mode,tsum_fintype,← sum_mul]
  exact congrArg (· * exp (-(B.level i).rate * t))
    (sum_coe_sort (B.level i).modes
      (fun j => (B.level i).c j * cos ⟪(B.level i).w j,x⟫))

end Bands
end
end PolarHeat
