/-
Real and imaginary parts of characteristic functions under convolution.
-/
import FirstFoot.SineSign
import Mathlib.Analysis.Calculus.SmoothSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

def evenPart (p : IntegerLaw) (θ : ℝ) := ∑' j : ℤ, p.mass j * cos (j*θ)

variable (p q : IntegerLaw)

theorem cosine (θ : ℝ) :
    HasSum (fun j : ℤ => p.mass j*cos (j*θ)) (p.evenPart θ) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded p.probability.summable fun i => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (p.positive _)]
  exact mul_le_of_le_one_right (p.positive _) (abs_cos_le_one _)

theorem sine (θ : ℝ) :
    HasSum (fun j : ℤ => p.mass j*sin (j*θ)) (p.oddPart θ) :=
  Sine.sum_eval p.probability.summable θ

theorem even_plus (θ : ℝ) :
    (p.plus q).evenPart θ = p.evenPart θ*q.evenPart θ-p.oddPart θ*q.oddPart θ := by
  have hc := sum_prod_real (p.cosine θ) (q.cosine θ)
  have hs := sum_prod_real (p.sine θ) (q.sine θ)
  refine ((p.plus q).cosine θ).unique (sum_diagonal (hc.sub hs) fun n => ?_)
  refine ((p.plus_sum q n).mul_right (cos (n*θ))).congr_fun fun j => ?_
  have he : cos (n*θ) = cos (j*θ)*cos ((↑(n-j:ℤ):ℝ)*θ)-sin (j*θ)*sin ((↑(n-j:ℤ):ℝ)*θ) := by
    rw [← cos_add,Int.cast_sub]
    congr 1
    ring
  rw [he]
  ring

theorem odd_plus (θ : ℝ) :
    (p.plus q).oddPart θ = p.oddPart θ*q.evenPart θ+p.evenPart θ*q.oddPart θ := by
  have hc := sum_prod_real (p.sine θ) (q.cosine θ)
  have hs := sum_prod_real (p.cosine θ) (q.sine θ)
  refine ((p.plus q).sine θ).unique (sum_diagonal (hc.add hs) fun n => ?_)
  refine ((p.plus_sum q n).mul_right (sin (n*θ))).congr_fun fun j => ?_
  have he : sin (n*θ) = sin (j*θ)*cos ((↑(n-j:ℤ):ℝ)*θ)+cos (j*θ)*sin ((↑(n-j:ℤ):ℝ)*θ) := by
    rw [← sin_add,Int.cast_sub]
    congr 1
    ring
  rw [he]
  ring

theorem even_flip (θ : ℝ) : p.flip.evenPart θ = p.evenPart θ := by
  refine (p.flip.cosine θ).unique (((Equiv.neg ℤ).hasSum_iff.mpr (p.cosine θ)).congr_fun fun j => ?_)
  simp [flip]

theorem odd_flip (θ : ℝ) : p.flip.oddPart θ = -p.oddPart θ := by
  refine (p.flip.sine θ).unique (((Equiv.neg ℤ).hasSum_iff.mpr (p.sine θ)).neg.congr_fun fun j => ?_)
  simp [flip]

theorem even_point (θ : ℝ) : point.evenPart θ = 1 := by
  refine (point.cosine θ).unique ((hasSum_ite_eq (0:ℤ) (1:ℝ)).congr_fun fun j => ?_)
  by_cases h : j = 0 <;> simp [point,h]

theorem odd_point (θ : ℝ) : point.oddPart θ = 0 := by
  refine (point.sine θ).unique (hasSum_zero.congr_fun fun j => ?_)
  by_cases h : j = 0 <;> simp [point,h]

theorem even_deriv (θ : ℝ) : HasDerivAt p.evenPart (-p.labelSine θ) θ := by
  let g := fun (j : ℤ) (x : ℝ) => p.mass j*cos (j*x)
  let d := fun (j : ℤ) (x : ℝ) => -(p.labelMass j * Sine.wave j x)
  have hd (j : ℤ) (x : ℝ) : HasDerivAt (g j) (d j x) x := by
    refine ((((hasDerivAt_id' x).const_mul (j:ℝ)).cos).const_mul _).congr_deriv ?_
    simp only [d,labelMass,Sine.wave]
    ring
  have hb (j : ℤ) (x : ℝ) : ‖d j x‖ ≤ |p.labelMass j| := by
    unfold d
    rw [norm_neg]
    exact Sine.majorant p.labelMass j x
  have hs := hasDerivAt_tsum (g := g) (g' := d) p.integrable.abs hd hb
    (y₀ := 0) (p.cosine 0).summable θ
  unfold d at hs
  rw [tsum_neg] at hs
  exact hs

end IntegerLaw

end
end HeatKernel.FirstFoot
