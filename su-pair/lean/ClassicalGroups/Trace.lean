/-
Two-sided comparison to the real trace, including the endpoints and
all angle collisions. The lower constant is a single strictly positive
coefficient in the determinant expansion.
-/
import ClassicalGroups.PairingHeat

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ} {t : ℝ}

theorem radial_smooth (r : ℕ) (ht : 0 < t) : ContDiff ℝ 2 (G.radial (r := r) t) :=
  (G.radial_flow r).spatial t ht

theorem radial_diff (r : ℕ) (ht : 0 < t) : Differentiable ℝ (G.radial (r := r) t) :=
  (G.radial_smooth r ht).differentiable (by norm_num)

theorem dir_lower (ht : 0 < t) {x : Coord r} (hx : 0 ≤ x) (i : Fin r) :
    G.slope r t ≤ dir (G.radial t) i x := by
  have h := slice_deriv (G.radial_diff _ ht) x i (x i)
  rw [Function.update_eq_self] at h
  apply ge_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  let y := Function.update x i (x i + s)
  have hy : x ≤ y := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [y,hs.le]
    simp [y,Function.update_of_ne hj]
  have he : ∑ j, (y j - x j) = s := by
    rw [sum_eq_single i]
    · simp [y]
    · intro j _ hj
      simp [y,Function.update_of_ne hj]
    · simp
  have hg := G.radial_gain ht hx hy
  rw [he,mul_comm] at hg
  simp only [slice, Function.update_eq_self,smul_eq_mul]
  exact (le_inv_mul_iff₀ hs).mpr hg

theorem dir_upper (r : ℕ) (ht : 0 < t) :
    ∃ C : ℝ, G.slope r t ≤ C ∧ ∀ x ∈ Set.Icc (0 : Coord r) 1,
      ∀ i : Fin r, dir (G.radial t) i x ≤ C := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : Coord r)) (b := 1)).exists_bound_of_continuousOn
    (f := fun x => fun i => dir (G.radial t) i x)
    (continuous_pi (fun i => (dir_smooth (G.radial_smooth r ht) i).continuous)).continuousOn
  refine ⟨max (G.slope r t) M,le_max_left ..,fun x hx i => ?_⟩
  exact (le_abs_self _).trans (((norm_le_pi_norm (fun j => dir (G.radial t) j x) i).trans
    (hM x hx)).trans (le_max_right ..))

def extra : Family → ℕ
  | .oddSO => 1
  | _ => 0

def realTrace (θ : Coord r) : ℝ := G.extra + ∑ i, 2 * cos (θ i)

theorem trace_dir (θ : Coord r) (i : Fin r) :
    dir G.realTrace i θ = -2 * sin (θ i) := by
  have e : slice G.realTrace θ i = fun s =>
      G.extra + ((∑ j ∈ univ.erase i, 2 * cos (θ j)) + 2 * cos s) := by
    funext s
    unfold slice realTrace
    rw [← sum_erase_add _ _ (mem_univ i),Function.update_self]
    congr 2
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [dir,e]
  exact (HasDerivAt.const_add _ (HasDerivAt.const_add _
    ((hasDerivAt_cos _).const_mul _))).deriv.trans (by ring)

theorem angular_dir (ht : 0 < t) (θ : Coord r) (i : Fin r) :
    dir (G.angular t) i θ = dir (G.radial t) i (coords θ) * (-sin (θ i)/2) :=
  dir_coords (G.radial_diff _ ht) θ i

theorem compare_trace (r : ℕ) (ht : 0 < t) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ θ : Coord r, (∀ i, θ i ∈ Set.Icc (0:ℝ) π) →
      ∀ i : Fin r, c * -dir G.realTrace i θ ≤ -dir (G.angular t) i θ ∧
        -dir (G.angular t) i θ ≤ C * -dir G.realTrace i θ := by
  obtain ⟨M,hM,hm⟩ := G.dir_upper r ht
  refine ⟨G.slope r t / 4, M/4, div_pos (G.slope_pos r ht) (by norm_num),
    by linarith, fun θ hθ i => ?_⟩
  rw [trace_dir,angular_dir _ ht]
  have hs := sin_nonneg_of_mem_Icc (hθ i)
  have hh := coords_mem θ
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (G.dir_lower ht hh.1 i) hs]
  · nlinarith [mul_le_mul_of_nonneg_right (hm _ hh i) hs]
end Family
end
end HeatKernel.ClassicalGroups
