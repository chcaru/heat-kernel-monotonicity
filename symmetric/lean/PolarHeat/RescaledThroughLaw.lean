/-
The exact Gaussian change of variables and its mass for the S₀ density.
-/
import PolarHeat.ConeCovariance
import PolarHeat.TerminalRescaling
import PolarHeat.ConeScaling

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

def tilted (R : ι → Factor V) (q : V) (t : ℝ) (x : V) :=
  D0 R q x * exp (-‖x‖^2/(4*t))

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma tilted_change (R : ι → Factor V) (q : V) (ht : 0 < t) (x : V) :
    (√t)^(finrank ℝ V) * tilted R q t (√t • x) = t^(depth R q) * density R q x := by
  rw [tilted,← mul_assoc,LocalData.D0_scale R q ht.le]
  change _ = _ * (D0 R q x * bell x)
  rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt ht.le,bell,mul_assoc]
  congr 3
  field_simp

theorem tilted_integral (R : ι → Factor V) (q : V) (ht : 0 < t) (f : V → ℝ) :
    (∫ x, tilted R q t x * f x) =
    t^(depth R q) * ∫ x, density R q x * f (√t • x) := by
  rw [translate_scale _ 0 (sqrt_pos.mpr ht),← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp only;rw [zero_add,← mul_assoc,tilted_change _ _ ht,mul_assoc]

theorem tilted_mass (R : ι → Factor V) (q : V) (ht : 0 < t) :
    (∫ x, tilted R q t x) = t^(depth R q) * μ0 R q := by
  simpa only [mul_one] using! tilted_integral R q ht (fun _ => 1)

end
end PolarHeat.Stratum
