/-
Coefficient uniqueness after grouping all tied rates, including multiplicities.
-/
import PolarHeat.SpectralKernel
import PolarHeat.Leading
import PolarHeat.PolarEquation

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {ι : Type} {D : Spectrum V ι} {r t : ℝ} {x u v : V}
    {L : Submodule ℤ V} {κ : Type} [Fintype κ] {R : κ → Factor V}


namespace Spectrum

def Extracts (D : Spectrum V ι) (f F : ℝ → ℝ) : Prop :=
  (∀ r ∉ Set.range D.rate, F r = 0) ∧
  ∀ t, 0 < t → HasSum (fun r => F r * exp (-r*t)) (f t)

namespace Extracts
omit [InnerProductSpace ℝ V]
variable {f g F G : ℝ → ℝ}

lemma add (a : D.Extracts f F) (b : D.Extracts g G) :
    D.Extracts (fun t => f t + g t) (fun r => F r + G r) := by
  refine ⟨fun r h => by simp only [a.1 r h,b.1 r h,add_zero],fun t h => ?_⟩
  simpa only [add_mul] using (a.2 t h).add (b.2 t h)

lemma mul (a : D.Extracts f F) (c : ℝ) :
    D.Extracts (fun t => c * f t) (fun r => c * F r) := by
  refine ⟨fun r h => by simp only [a.1 r h,mul_zero],fun t h => ?_⟩
  simpa only [mul_assoc] using (a.2 t h).mul_left c

lemma sum {f F : κ → ℝ → ℝ} (a : ∀ i, D.Extracts (f i) (F i)) :
    D.Extracts (fun t => ∑ i, f i t) (fun r => ∑ i, F i r) := by
  refine ⟨fun r h => sum_eq_zero fun i _ => (a i).1 r h,fun t h => ?_⟩
  simpa only [sum_mul] using hasSum_sum (s := (univ : Finset κ)) (fun i _ => (a i).2 t h)


lemma unique (a : D.Extracts f F) (b : D.Extracts g G)
    (he : ∀ t, 0 < t → f t = g t) (r : ℝ) : F r = G r := by
  have hs (t : ℝ) (ht : 0 < t) :
      HasSum (fun c : Set.range D.rate => (F c - G c) * exp (-c.val*t)) 0 := by
    refine (hasSum_subtype_iff_of_support_subset (s := Set.range D.rate)
      (f := fun c => (F c - G c) * exp (-c*t)) ?_).mpr ?_
    · exact fun y hy => by_contra fun hn =>
        hy (by simp [a.1 y hn,b.1 y hn])
    simpa [he t ht,sub_mul] using (a.2 t ht).sub (b.2 t ht)
  let S : HeatSeries (Set.range D.rate) := {
    rate := Subtype.val
    coeff := fun c => F c - G c
    nonneg := by rintro ⟨_,i,rfl⟩;exact D.nonneg i
    finite := by
      intro R
      refine Set.Finite.of_injOn (t := D.rate '' {i | D.rate i ≤ R}) ?_
        Subtype.val_injective.injOn ((D.finite R).image _)
      rintro ⟨_,i,rfl⟩ h
      exact ⟨i,h,rfl⟩
    summable := fun t ht => (hs t ht).summable }
  by_cases hr : r ∈ Set.range D.rate
  · let u : S.rate ⁻¹' {r} := ⟨⟨r,hr⟩,rfl⟩
    have ho := S.zero_iff.mp (fun t ht => (hs t ht).tsum_eq) r
    rw [HeatSeries.mass,tsum_eq_single u (by
      rintro ⟨⟨c,hc⟩,h⟩ hn
      exact (hn (Subtype.ext (Subtype.ext h))).elim)] at ho
    exact sub_eq_zero.mp ho
  rw [a.1 r hr,b.1 r hr]

end Extracts

end Spectrum
end
end PolarHeat
