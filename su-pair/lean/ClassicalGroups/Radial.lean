/-
The entire radial series in x = (1 + cos θ)/2. The time convention is
∂t = Δ, with squared length ∑ dθᵢ² on the torus.
-/
import ClassicalGroups.Positive
import ClassicalGroups.StrictMinors

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ} {t : ℝ} {x y : Coord r}

def coefficients (r : ℕ) (t : ℝ) (k : ℕ) (i : Fin r) := G.scale k * G.block r t k i

def ground (r : ℕ) := G.leading (@Fin.val r) * ∏ i : Fin r, G.scale i

def factor (r : ℕ) (t : ℝ) := exp (G.energy (@Fin.val r) * t) / G.ground r

def radial (t : ℝ) (x : Coord r) := G.factor r t * synth (G.coefficients r t) x

def slope (r : ℕ) (t : ℝ) := G.factor r t * (Matrix.of (G.coefficients r t ∘ oneBox)).det /
    (r.factorial : ℝ)

theorem decay_coefficients (r : ℕ) (ht : 0 < t) : decay (G.coefficients r t) := by
  intro i B hB
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    (G.amplitude_weight i.rev ht (show 0 ≤ B * 6 by positivity))
  intro k
  simp only [coefficients,block,mul_pow,norm_mul,Real.norm_of_nonneg (G.scale_pos k).le]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.scale_bound k)
    (pow_nonneg hB _)) (norm_nonneg _)

theorem positive_coefficients (r : ℕ) (ht : 0 < t) : positiveMinors (G.coefficients r t) := by
  intro K hk
  have h := mul_pos (prod_pos (s := univ) fun i _ => G.scale_pos (K i)) (G.minor_pos hk ht)
  rw [minor,← Matrix.det_mul_column] at h
  exact h

theorem ground_pos (r : ℕ) : 0 < G.ground r :=
  mul_pos (G.leading_pos (fun _ _ h => h)) (prod_pos fun i _ => G.scale_pos i)

theorem factor_pos (r : ℕ) (t : ℝ) : 0 < G.factor r t := div_pos (exp_pos _) (G.ground_pos _)

theorem radial_analytic (ht : 0 < t) (x : Coord r) : AnalyticAt ℝ (G.radial t) x :=
  analyticAt_const.mul ((G.decay_coefficients r ht).analytic x)

theorem radial_continuous (r : ℕ) (ht : 0 < t) : Continuous (G.radial (r := r) t) :=
  continuous_const.mul (G.decay_coefficients r ht).continuous

theorem radial_symmetric (ht : 0 < t) (x : Coord r) (σ : Equiv.Perm (Fin r)) :
    G.radial t (x ∘ σ) = G.radial t x := by
  rw [radial, radial, (G.decay_coefficients r ht).symmetric]

theorem radial_pos (ht : 0 < t) (hx : 0 ≤ x) : 0 < G.radial t x :=
  mul_pos (G.factor_pos _ _) ((G.positive_coefficients _ ht).pos (G.decay_coefficients _ ht) hx)

theorem slope_pos (r : ℕ) (ht : 0 < t) : 0 < G.slope r t :=
  div_pos (mul_pos (G.factor_pos r t) (G.positive_coefficients r ht _ (oneBox_strict r)))
    (by positivity)

theorem radial_gain (ht : 0 < t) (hx : 0 ≤ x) (he : x ≤ y) :
    G.slope r t * ∑ i, (y i - x i) ≤ G.radial t y - G.radial t x := by
  cases r with
  | zero =>
    have e : y = x := Subsingleton.elim ..
    simp [e]
  | succ r =>
    have h := (G.positive_coefficients _ ht).gain (G.decay_coefficients _ ht) hx he
    rw [slope,div_mul_eq_mul_div,div_le_iff₀ (by positivity),radial,radial]
    convert mul_le_mul_of_nonneg_left h (G.factor_pos (r+1) t).le using 1 <;> ring

theorem radial_strict (ht : 0 < t) (hx : 0 ≤ x) (he : x < y) :
    G.radial t x < G.radial t y := by
  have h : ∃ i, x i < y i := by
    by_contra! hall
    exact he.not_ge hall
  obtain ⟨i, hi⟩ := h
  have hs := sum_pos' (s := univ) (f := fun j => y j - x j)
    (fun j _ => sub_nonneg.mpr (he.le j)) ⟨i,mem_univ i,sub_pos.mpr hi⟩
  exact sub_pos.mp ((mul_pos (G.slope_pos r ht) hs).trans_le (G.radial_gain ht hx he.le))
end Family
end
end HeatKernel.ClassicalGroups
