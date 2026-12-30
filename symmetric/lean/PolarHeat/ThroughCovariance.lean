/-
The normalized through-wall Gaussian acts as twice the identity on every common tangent direction.
-/
import PolarHeat.ThroughDirection
import PolarHeat.CompactTranslation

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

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

variable {b : ContDiffBump (0:V)} {ℓ : V →L[ℝ] ℝ}

variable (hv : ∀ i ∈ thru R q, ⟪(R i).a,v⟫ = 0)
include hv

lemma through_zero (ℓ : V →L[ℝ] ℝ)
    (b : ContDiffBump (0:V)) (ht : 0 < t) :
    (∫ x, (density R q x * ℓ v - (1/2) * (density R q x * cross v ℓ x x)) * b (t • x) +
        density R q x * ℓ x * (t * D v (⇑b) (t • x))) = 0 := by
  let F := fun x : V => bell x * ℓ x * b (t • x)
  have hb : ContDiff ℝ ∞ (bell : V → ℝ) := ((contDiff_id.norm_sq ℝ).neg.div_const 4).exp
  have hf : ContDiff ℝ ∞ F :=
    (hb.mul ℓ.contDiff).mul (b.contDiff.comp (contDiff_const.smul contDiff_id))
  have hk : HasCompactSupport F :=
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne')).mul_left
  have hl : LocallyLipschitz (fun z => D0 R q z * F z) :=
    lip_mul (weight_lip R q _) ((hf.of_le (by decide : (1:WithTop ℕ∞) ≤ ∞)).locallyLipschitz)
  exact (lip_integral hl hk.mul_left v
    (Eventually.of_forall (through_derivative hv ℓ b t))).2

theorem through_moment (ℓ : V →L[ℝ] ℝ) :
    moment2 R q (cross v ℓ) = 2 * μ0 R q * ℓ v := by
  let b : ContDiffBump (0:V) := ⟨1,2,by norm_num,by norm_num⟩
  have hf := (gauss_int R q (thru R q)).mul_const (ℓ v)
  have hg := (form_int R q (cross v ℓ)).const_mul (1/2)
  have hi : Integrable (fun x => density R q x * ℓ x) := by
    refine density_bound R q ℓ.continuous (C := ‖ℓ‖) (n := 1) fun x => (ℓ.le_opNorm x).trans ?_
    rw [pow_one]
    gcongr
    simp
  have ht := integral_dilate (hf.sub hg) hi v b
  have hz := tendsto_nhds_unique ht (tendsto_const_nhds (x := (0:ℝ)) |>.congr'
    (by filter_upwards [self_mem_nhdsWithin] with t hp using (through_zero hv ℓ b hp).symm))
  rw [integral_sub' hf hg,integral_mul_const,integral_const_mul] at hz
  change μ0 R q * ℓ v - 1/2 * moment2 R q (cross v ℓ) = 0 at hz
  linarith

end
end PolarHeat.Stratum
