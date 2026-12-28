/-
A common summable majorant for the directional derivative in a cube of diagonal velocities.
-/
import ClassicalGroups.TraceOrbit

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

def cube (n : ℕ) := Set.Icc (-1:Vec n) 1

def mix (u v : Vec n) (s : ℝ) := u+s • v

theorem balanced (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) (s : ℝ) :
    ∑ i, mix u v s i = 0 := by
  simp [mix,sum_add_distrib,← mul_sum,hu,hv]

def line (u v : Vec n) (z : ℂ) : Mat n :=
  Matrix.diagonal fun i => Complex.exp (((u i:ℂ)+z*v i)*(2*π*Complex.I))

theorem line_real (u v : Vec n) (s : ℝ) : line u v s = point (mix u v s) := by
  simp [line,point,mix,Function.comp_def,phase]

theorem line_diff (u v : Vec n) : Differentiable ℂ (line u v) := by
  let d := (Matrix.diagonalLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap
  have h : Differentiable ℂ (fun z : ℂ => fun i => Complex.exp
      (((u i:ℂ)+z*v i)*(2*π*Complex.I))) := by
    apply differentiable_pi.mpr
    intro i
    fun_prop
  exact d.differentiable.comp h

theorem line_bound (n : ℕ) :
    ∃ B : ℝ, ∀ u ∈ cube n, ∀ v ∈ cube n, ∀ z ∈ Metric.closedBall (0:ℂ) 1,
      MatrixHeat.gauge (line u v z)*n ≤ B := by
  let f (a : Vec n × Vec n × ℂ) := MatrixHeat.gauge (line a.1 a.2.1 a.2.2)*n
  have hf : Continuous f := by
    refine Continuous.mul (MatrixHeat.gauge_cont.comp ?_) continuous_const
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simp only [line,Matrix.diagonal_apply,h,if_false,if_true] <;> fun_prop
  have hc : IsCompact (cube n) := isCompact_Icc
  obtain ⟨B,hB⟩ := (hc.prod (hc.prod (isCompact_closedBall (0:ℂ) 1))).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨B,fun u hu v hv z hz => ?_⟩
  have hb := hB (u,v,z) ⟨hu,hv,hz⟩
  rw [Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

def bound (t B : ℝ) (l : Label n) :=
  MatrixHeat.factor n (∑ i, l.val i) t t B * ‖weight (t/2) l.val‖

theorem bound_sum (n : ℕ) (ht : 0 < t) (B : ℝ) : Summable (bound (n := n) t B) := by
  rw [← (Equiv.ofBijective flatten (flat_bijective n)).summable_iff]
  apply Summable.of_norm
  rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun j => ?_,Summable.of_finite⟩
  simp only [Equiv.ofBijective_apply,Function.comp_apply,flatten,bound]
  have he (l : Lattice.Fiber n j.val) : ∑ i, l.val i = (j.val:ℤ) := l.property
  simp only [he]
  exact ((weight_sum (n:=n) (by positivity : 0 < t/2) j.val).norm.mul_left
    (MatrixHeat.factor n j.val t t B)).norm
end
end HeatKernel.FirstFoot.Spectral
