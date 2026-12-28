/-
Two endpoint coefficients give the complete Hessian of a smooth power sum profile.
-/
import ClassicalGroups.Mixed

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

variable {m : ℕ} {F : Coord m → ℝ}

def coef (F : Coord m → ℝ) (u : Coord m) (z : ℝ) :=
  (∑ i : Fin m, dir F i u * ((i.val+1:ℝ) * z ^ i.val)) / 2

def listS (m : ℕ) (P : group T) : Coord m := fun i => moment P (i.val+1)

theorem mixed_chain (hp : P * P = 1) (hx : X ∈ T.lie) (hy : Y ∈ T.lie)
    (hf : ContDiff ℝ 2 F) : along hx (along hy (F ∘ listS m)) P =
    ∑ i : Fin m, dir F i (listS m P) *
      along hx (along hy (fun Q => moment Q (i.val+1))) P := by
  let u (i : Fin m) (Q : group T) := moment Q (i.val+1)
  let U := fun s => listS m (P * ray hx s)
  let V := fun s i => along hx (u i) (P * ray hx s)
  have hu (i : Fin m) : Regular 2 (u i) := moment_reg _
  have hr (i : Fin m) : Regular 1 (u i) := (hu i).lower (by norm_num)
  have ha (i) := chain_first ((dir_smooth hf i).differentiable one_ne_zero) U V 0
    (fun j => (hr j).deriv hx P 0)
  have hb (i) := ((Regular.step (k := 1) (hu i) hy).deriv hx P 0)
  have he : along hy (F ∘ listS m) = fun Q =>
      ∑ i, dir F i (listS m Q) * along hy (u i) Q :=
    funext (along_chain (hf.differentiable (by norm_num)) hr hy)
  rw [he]
  have hh := HasDerivAt.fun_sum (u := univ)
    (A := fun i z => dir F i (U z) * along hy (u i) (P * ray hx z))
    (fun i _ => (ha i).fun_mul (hb i))
  simpa only [U,u,ray_zero,mul_one,first_zero hp hy,mul_zero,zero_add] using! hh.deriv

theorem mixed_coef (hp : P * P = 1) (hx : X ∈ T.lie) (hy : Y ∈ T.lie)
    (hf : ContDiff ℝ 2 F) : along hx (along hy (F ∘ listS m)) P =
    coef F (listS m P) 0 * traceForm ((1-B P) * X * (1-B P)) Y -
    coef F (listS m P) 1 * traceForm (B P * X * B P) Y := by
  rw [mixed_chain hp hx hy hf,coef,coef,sum_div,sum_div,sum_mul,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [hess_moment hp hx hy]
  ring
end Polar
end
end HeatKernel.ClassicalGroups
