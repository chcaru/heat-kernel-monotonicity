/-
All tangent directions to the through-walls leave the leading density invariant.
-/
import PolarHeat.CutoffIdentity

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

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma through_translation (x : V) (s : ℝ) : D0 R q (x+s • v) = D0 R q x := by
  rw [add_comm]
  apply weight_add
  intro i hi
  rw [real_inner_smul_right,hv i hi,mul_zero]

omit [MeasurableSpace V] [BorelSpace V] in
theorem through_derivative (ℓ : V →L[ℝ] ℝ)
    (b : ContDiffBump (0:V)) (t : ℝ) (x : V) :
    HasDerivAt (fun s : ℝ => let y := x+s • v
      D0 R q y * (bell y * ℓ y * b (t • y)))
      ((density R q x * ℓ v - (1/2) * (density R q x * cross v ℓ x x)) * b (t • x) +
        density R q x * ℓ x * (t * D v (⇑b) (t • x))) 0 := by
  have he : HasDerivAt (fun s : ℝ => ℓ (x+s • v)) (ℓ v) 0 := by
    simpa using! fixed_line (ℓ.differentiableAt (x := x)) v
  have hd : HasDerivAt (fun s : ℝ => D0 R q (x+s • v)) 0 0 := by
    simp only [through_translation hv]
    exact hasDerivAt_const _ _
  convert! hd.fun_mul (((bell_line x v).fun_mul he).fun_mul (dilate_derivative b x v t)) using 1
  simp only [zero_smul,add_zero,density,gauss,D0,cross_apply]
  ring

end
end PolarHeat.Stratum
