/-
Differentiate the weighted Gaussian times a linear functional in a through-wall tangent direction.
-/
import PolarHeat.CutoffLimit
import PolarHeat.ConeGaussian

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

def cross (v : V) (ℓ : V →L[ℝ] ℝ) : Form V := (innerSL ℝ v).smulRight ℓ

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma cross_apply (v : V) (ℓ : V →L[ℝ] ℝ) (x : V) : cross v ℓ x x = ⟪v,x⟫ * ℓ x := rfl

omit [MeasurableSpace V] [BorelSpace V] in
lemma dilate_derivative (b : ContDiffBump (0:V)) (x v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => b (t • (x + s • v))) (t * D v (⇑b) (t • x)) 0 := by
  have hd := at_zero (f := ⇑b) b.contDiff (t • x) (t • v)
  simpa only [smul_add,smul_comm t _ v,D,map_smul,smul_eq_mul] using hd

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma bell_line (x v : V) :
    HasDerivAt (fun s : ℝ => bell (x + s • v)) (-bell x / 2 * ⟪v,x⟫) 0 := by
  have ha := at_zero (Face.smooth_bell 1 1) x v
  rw [Face.bell_D] at ha
  simpa [Face.bell,bell] using! ha

omit [MeasurableSpace V] [BorelSpace V] in
theorem cutoff_identity (h : StarFlow R G) (q : V) (ℓ : V →L[ℝ] ℝ)
    (b : ContDiffBump (0:V)) (t : ℝ) (x : V) :
    let v := wallVector R q
    HasDerivAt (fun s : ℝ => let y := x+s • v
      D0 R q y * (bell y * ℓ y * b (t • y)))
      ((density R q x * ℓ v - (1/2) * (density R q x * cross v ℓ x x)) * b (t • x) +
        density R q x * ℓ x * (t * D v (⇑b) (t • x))) 0 := by
  let v := wallVector R q
  have he : HasDerivAt (fun s : ℝ => ℓ (x+s • v)) (ℓ v) 0 := by
    simpa using! fixed_line (ℓ.differentiableAt (x := x)) v
  have hd : HasDerivAt (fun s : ℝ => D0 R q (x+s • v)) 0 0 := by
    simp only [v,vector_invariant h]
    exact hasDerivAt_const _ _
  convert! hd.fun_mul (((bell_line x v).fun_mul he).fun_mul (dilate_derivative b x v t)) using 1
  simp only [zero_smul,add_zero,density,gauss,D0,cross_apply,v]
  ring
end
end PolarHeat.Stratum
