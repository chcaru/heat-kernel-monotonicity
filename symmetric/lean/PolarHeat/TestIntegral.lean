/-
The radial heat equation gives an exact test integral and a conserved positive mass.
-/
import PolarHeat.TermwiseProjection

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

open MeasureTheory Module

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V} {f g : V → ℝ}
namespace Average

variable (b : Average L μ K) [IsProbabilityMeasure μ]


variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    {e : ℝ} {n : ι → ℕ}

include b

lemma projection (p : RadialLaw L R D) (hn : Natural R n) (hf : Test L R e f)
    (ht : 0 < t) :
    (∫ x,jac R n x * f x * D.profile t x ∂μ) =
      (∫ x,jac R n x * f x * D.layer (rate e) x ∂μ) * exp (-(rate e)*t) := by
  have hc : Continuous (fun x => jac R n x * f x) := (jac_limited R n).1.mul hf.2.1.continuous
  have hs := b.series p.positive hc ht
  change HasSum (fun r => (∫ x,jac R n x * f x * D.layer r x ∂μ) * exp (-r*t)) _ at hs
  rw [← hs.tsum_eq,tsum_eq_single (rate e)]
  intro a ha
  let u := a/(2*π)^2
  have hu : rate u = a := mul_div_cancel₀ _ (by positivity)
  have he : e ≠ u := fun h => ha (hu.symm.trans (congrArg rate h.symm))
  have hg : Test L R u (D.layer a) := by
    refine ⟨D.layer_periodic p.periodic a,D.layer_smooth a,fun x hx => ?_⟩
    rw [hu]
    exact D.layer_equation R x (fun t ht => p.equation t ht x hx) a
  rw [b.orthogonal p.form hn hf hg he,zero_mul]

lemma conserved (p : RadialLaw L R D) (hn : Natural R n) (ht : 0 < t) :
    (∫ x,jac R n x * D.profile t x ∂μ) = ∫ x,jac R n x * D.layer 0 x ∂μ := by
  have hf : Test L R 0 (fun _ => 1) :=
    ⟨fun _ _ _ => rfl,contDiff_const,fun x _ => by simp [radialOp,rate,second]⟩
  simpa [rate] using b.projection p hn hf ht

lemma mass_pos (p : RadialLaw L R D) (hn : Natural R n) (h : ∀ x, 0 < D.profile 1 x) :
    0 < (∫ x,jac R n x * D.layer 0 x ∂μ) := by
  obtain ⟨x,hx⟩ := (free_dense p.form).nonempty
  rw [← b.conserved p hn one_pos]
  refine b.positive ((jac_limited R n).1.mul (D.spatial one_pos).continuous) ?_
    (fun y => mul_nonneg (jac_nonneg ..) (h y).le) (mul_pos (jac_pos n hx) (h x))
  intro y z hz
  simp only [jac_periodic p.form n y z hz,p.periodic _ one_pos y z hz]

end Average
end
end PolarHeat.Harmonic
