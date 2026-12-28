/-
Factoring the probability of a tuple into its translation class and a one-dimensional Gaussian.
-/
import ClassicalGroups.GaussianExcess

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open Transitions (Label)
open Weyl (factorials factorials_pos rhoSq casimir)

def classScale (n : ℕ) (t s : ℝ) := factorials n^2*exp (-t*rhoSq n)/H n t s

theorem scale_pos (n : ℕ) (ht : 0 < t) (s : ℝ) : 0 < classScale n t s := by
  have := factorials_pos n
  have := H_pos n ht s
  unfold classScale;positivity

theorem class_sum {f : Config n → ℝ} {a : ℝ} (hn : 0 < n) (h : HasSum f a) :
    HasSum (fun m : Label n => ∑' j : ℤ, f (unpack (m,j))) a := by
  have hh : HasSum (fun p : Label n × ℤ => f (unpack p)) a :=
    (Equiv.hasSum_iff (Equiv.ofBijective _ (cells hn))).mpr h
  exact hh.prod_fiberwise fun m => (hh.summable.prod_factor m).hasSum

theorem class_S (hn : 0 < n) (s : ℝ) (m : Label n) (j : ℤ) :
    S s (unpack (m,j)) = (n:ℝ)*(j+(s+offset m.val)) := by
  simp [S_eq,total,coord,y,offset,unpack,sum_add_distrib]
  field_simp;ring

theorem class_Q (hn : 0 < n) (s : ℝ) (m : Label n) (j : ℤ) :
    Q s (unpack (m,j)) = casimir m.val + rhoSq n + (n:ℝ)*(j+(s+offset m.val))^2 := by
  have he := centered_cost hn s (unpack (m,j))
  rw [class_S hn] at he
  unfold unpack at he ⊢
  rw [Transitions.energy_shift hn] at he
  field_simp at he
  linarith only [he]

theorem class_law (hn : 0 < n) (t s : ℝ) (m : Label n) (j : ℤ) :
    law t s (unpack (m,j)) =
      classScale n t s*Transitions.mass t m.val*g (n*t) (j+(s+offset m.val)) := by
  rw [law,mass,volume_eq,class_Q hn]
  unfold unpack
  rw [size_shift,classScale,Transitions.mass,g,
    show -t*(casimir m.val+rhoSq n+n*((j:ℝ)+(s+offset m.val))^2) =
      -t*casimir m.val + -t*rhoSq n + -(n*t)*((j:ℝ)+(s+offset m.val))^2 by ring,
    exp_add,exp_add]
  ring


theorem translated (hn : 0 < n) (ht : 0 < t) (hb : 5.5 ≤ n*t) : Translated n t := by
  have h := class_sum hn ((symmetric_half.squares ht n).sub
    ((law_sum n ht (1/2)).mul_right (0.26*(n:ℝ)^2)))
  rw [one_mul] at h
  rw [Translated,← sub_nonpos,← h.tsum_eq]
  apply tsum_nonpos
  intro m
  let a := classScale n t (1/2)*Transitions.mass t m.val*(n:ℝ)^2
  have he (j : ℤ) : law t (1/2) (unpack (m,j))*S (1/2) (unpack (m,j))^2 -
      law t (1/2) (unpack (m,j))*(0.26*(n:ℝ)^2) =
      a*excess (n*t) (j+(1/2+offset m.val)) := by
    rw [class_S hn,class_law hn,excess]
    unfold a;ring
  simp only [he,tsum_mul_left]
  apply mul_nonpos_of_nonneg_of_nonpos _ (conditional_excess hb _)
  exact mul_nonneg (mul_nonneg (scale_pos _ ht _).le (Transitions.mass_nonneg _ _)) (sq_nonneg _)

/-- The full intermediate time band, for all degrees from 49. -/
theorem seven_band (b : Fin n) (h : InBand n t) (hl : 5.55 ≤ n*t) (hu : n*t ≤ 13.5) :
    deriv (ShortTime.F b) t < 0 := by
  have ht : 0 < t := pos_of_mul_pos_right (by linarith : 0 < n*t) (Nat.cast_nonneg _)
  exact middle_grid b h (move_bound (Fin.pos b) ht (by linarith))
    (translated (Nat.succ_pos _) ht (by push_cast;linarith)) hl hu
end
end HeatKernel.FirstFoot.Ensemble
