/-
Sharp angular consequences for the unique heat solution, without a
regular-chamber restriction. The closed endpoint of a ray is included.
-/
import ClassicalGroups.Trace

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ} {t : ℝ}

theorem strict_partial (ht : 0 < t) (θ : Coord r) (i : Fin r) (h : θ i ∈ Set.Ioo 0 π) :
    dir (G.angular t) i θ < 0 := by
  rw [angular_dir _ ht]
  have hg := (G.slope_pos _ ht).trans_le (G.dir_lower ht (coords_mem θ).1 i)
  exact mul_neg_of_pos_of_neg hg (div_neg_of_neg_of_pos
    (neg_neg_of_pos (sin_pos_of_mem_Ioo h)) (by norm_num))

theorem angular_critical (ht : 0 < t) (θ : Coord r) :
    (∀ i, dir (G.angular t) i θ = 0) ↔ ∀ i, sin (θ i) = 0 := by
  refine forall_congr' fun i => ?_
  have hg := (G.slope_pos _ ht).trans_le (G.dir_lower ht (coords_mem θ).1 i)
  rw [angular_dir _ ht]
  simp [hg.ne']

theorem critical_box (ht : 0 < t) {θ : Coord r} (h : ∀ i, θ i ∈ Set.Icc (0:ℝ) π) :
    (∀ i, dir (G.angular t) i θ = 0) ↔ ∀ i, θ i = 0 ∨ θ i = π := by
  rw [angular_critical _ ht]
  refine forall_congr' fun i => ?_
  constructor
  · intro e
    by_contra! hn
    exact (sin_pos_of_mem_Ioo ⟨lt_of_le_of_ne (h i).1 hn.1.symm,
      lt_of_le_of_ne (h i).2 hn.2⟩).ne' e
  · rintro (he|he) <;> simp [he]

theorem radial_min (ht : 0 < t) {x : Coord r} (hx : 0 ≤ x) :
    G.radial t (0 : Coord r) ≤ G.radial t x ∧ (G.radial t x = G.radial t (0 : Coord r) ↔ x = 0) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have hh := G.radial_strict ht le_rfl h
  exact ⟨hh.le,iff_of_false hh.ne' h.ne'⟩

theorem angular_min (ht : 0 < t) {θ : Coord r} (h : ∀ i, θ i ∈ Set.Icc (0:ℝ) π) :
    (∀ x : Coord r, G.angular t θ ≤ G.angular t x) ↔ ∀ i, θ i = π := by
  have hp : coords (fun _ : Fin r => π) = 0 := funext fun _ => point_pi
  have hm := G.radial_min ht (coords_mem θ).1
  constructor
  · intro hs i
    have he := hs (fun _ => π)
    rw [angular,angular,hp] at he
    have h' := hm.2.mp (le_antisymm he hm.1)
    exact point_strict.injOn (h i) ⟨pi_pos.le,le_rfl⟩ ((congrFun h' i).trans point_pi.symm)
  · intro he x
    rw [show θ = fun _ => π from funext he,angular,hp]
    exact (G.radial_min ht (coords_mem x).1).1

theorem point_abs (s : ℝ) : point |s| = point s := by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs,point_even]

theorem coords_strict {θ : Coord r} (h : ∀ i, |θ i| ≤ π) (hn : θ ≠ 0) :
    StrictAntiOn (fun s => coords (s • θ)) (Set.Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have hm {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (i : Fin r) :
      |s * θ i| ∈ Set.Icc (0:ℝ) π := by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact ⟨mul_nonneg hs.1 (abs_nonneg _),
      (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (h i)⟩
  have he (s : ℝ) (i : Fin r) : coords (s • θ) i = point |s * θ i| := (point_abs _).symm
  refine lt_of_le_not_ge (fun i => ?_) ?_
  · simp only [he]
    exact point_strict.antitoneOn (hm ha i) (hm hb i)
      (by rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hb.1]
          exact mul_le_mul_of_nonneg_right hab.le (abs_nonneg _))
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hs : |a * θ i| < |b * θ i| := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hb.1]
      exact mul_lt_mul_of_pos_right hab (abs_pos.mpr hi)
    intro hf
    have hl := hf i
    simp only [he] at hl
    exact (point_strict (hm ha i) (hm hb i) hs).not_ge hl

theorem angular_ray (ht : 0 < t) {θ : Coord r} (h : ∀ i, |θ i| ≤ π) (hn : θ ≠ 0) :
    StrictAntiOn (fun s => G.angular t (s • θ)) (Set.Icc (0:ℝ) 1) :=
  fun _ ha _ hb hab => G.radial_strict ht (coords_mem _).1 (coords_strict h hn ha hb hab)

theorem any_ray {F : ℝ → Coord r → ℝ} (hf : G.Flow r F) (ht : 0 < t)
    {θ : Coord r} (h : ∀ i, |θ i| ≤ π) (hn : θ ≠ 0) :
    StrictAntiOn (fun s => F t (coords (s • θ))) (Set.Icc (0:ℝ) 1) := by
  change StrictAntiOn (fun s => (F t ∘ coords) (s • θ)) _
  rw [G.flow_angles hf ht]
  exact G.angular_ray ht h hn
end Family
end
end HeatKernel.ClassicalGroups
