/-
Crystallographic checks on a generating set. The evenness test
gives a global length bound; the reflection test gives preservation
on every integer combination.
-/
import PolarHeat.Facets

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {x y : V} {A : Set V}

def Multiple (r u : ℝ) := ∃ k : ℤ, u = k * r

lemma integral_pair (h : ∀ x ∈ A, ∀ y ∈ A, Multiple r ⟪x,y⟫)
    (hx : x ∈ Submodule.span ℤ A) (hy : y ∈ Submodule.span ℤ A) : Multiple r ⟪x,y⟫ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a+b, by rw [inner_add_right, ha, hb, Int.cast_add, add_mul]⟩
    | smul k y _ hy =>
      obtain ⟨a, ha⟩ := hy
      exact ⟨k*a, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, ha, Int.cast_mul, mul_assoc]⟩
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact ⟨a+b, by rw [inner_add_left, ha, hb, Int.cast_add, add_mul]⟩
  | smul k u _ hu =>
    obtain ⟨a, ha⟩ := hu
    exact ⟨k*a, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, ha, Int.cast_mul, mul_assoc]⟩

lemma even_span (h0 : ∀ x ∈ A, ‖x‖ ^ 2 = 2 * r)
    (h : ∀ x ∈ A, ∀ y ∈ A, Multiple r ⟪x,y⟫)
    (hx : x ∈ Submodule.span ℤ A) : Multiple (2 * r) (‖x‖ ^ 2) := by
  induction hx using Submodule.span_induction with
  | mem v hv => exact ⟨1, by simp [h0 v hv]⟩
  | zero => exact ⟨0, by simp⟩
  | add u v hu hv eu ev =>
    obtain ⟨a, ha⟩ := eu
    obtain ⟨b, hb⟩ := ev
    obtain ⟨k, hk⟩ := integral_pair h hu hv
    refine ⟨a+k+b, ?_⟩
    rw [norm_add_sq_real, ha, hb, hk, Int.cast_add, Int.cast_add]
    ring
  | smul k u hu eu =>
    obtain ⟨a, ha⟩ := eu
    refine ⟨k^2*a, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha,
      Int.cast_mul, Int.cast_pow, mul_assoc]

lemma min_even (hr : 0 < r) (h0 : ∀ x ∈ A, ‖x‖ ^ 2 = 2 * r)
    (h : ∀ x ∈ A, ∀ y ∈ A, Multiple r ⟪x,y⟫) :
    ∀ x ∈ Submodule.span ℤ A, x ≠ 0 → 2 * r ≤ ‖x‖ ^ 2 := by
  intro x hx hn
  obtain ⟨k, he⟩ := even_span h0 h hx
  have hp : 0 < (k : ℝ) := pos_of_mul_pos_left
    (he ▸ (pow_pos (norm_pos_iff.mpr hn) 2)) (by positivity : 0 ≤ 2*r)
  have hk : 0 < k := by exact_mod_cast hp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  rw [he]
  exact le_mul_of_one_le_left (by positivity) hk'


lemma preserved (w : Mirror V)
    (h : ∀ z ∈ A, w.linear z ∈ Submodule.span ℤ A) :
    ∀ z ∈ Submodule.span ℤ A, w.linear z ∈ Submodule.span ℤ A := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul k x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ k hx

lemma reflect_coeff {w : Mirror V} {L : Submodule ℤ V} (hx : x ∈ L)
    {k : ℝ} (hy : k • w.n ∈ L) (hn : 0 < ‖w.n‖ ^ 2)
    (he : 2 * ⟪w.n,x⟫ = k * ‖w.n‖ ^ 2) : w.linear x ∈ L := by
  rw [Mirror.linear_eq, he, mul_div_cancel_right₀ _ hn.ne']
  exact L.sub_mem hx hy

lemma reflect_root {w : Mirror V} {c : ℝ} (hc : c ≠ 0) (hr : 0 < r)
    (hne : w.n = c • y)
    (hy : y ∈ Submodule.span ℤ A) (hy' : ‖y‖ ^ 2 = 2 * r)
    (h : ∀ u ∈ A, ∀ v ∈ A, Multiple r ⟪u,v⟫) :
    ∀ z ∈ Submodule.span ℤ A, w.linear z ∈ Submodule.span ℤ A := by
  intro z hz
  obtain ⟨k,hk⟩ := integral_pair h hy hz
  have he : ‖w.n‖ ^ 2 = c ^ 2 * (2 * r) := by
    rw [hne, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hy']
  apply reflect_coeff hz (k := (k : ℝ) / c)
  · rw [hne, ← mul_smul, div_mul_cancel₀ _ hc, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ k hy
  · rw [he]; positivity
  · rw [he, hne, real_inner_smul_left, hk]
    field_simp


lemma mirror_fixes {w : Mirror V} (h : ⟪w.n,x⟫ = 0) : w.linear x = x := by
  simp [Mirror.linear_eq, h]

lemma mirror_swap {w : Mirror V} {c : ℝ} (hc : c ≠ 0) (h : w.n = c • (x - y))
    (he : ‖x‖ ^ 2 = ‖y‖ ^ 2) : w.linear x = y := by
  by_cases hxy : x = y
  · simp [Mirror.linear_eq, h, hxy]
  have hi : 2 * ⟪x-y,x⟫ = ‖x-y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm x y, he]
    ring
  rw [Mirror.linear_eq, h, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_left_comm, hi, ← mul_smul]
  rw [show c * ‖x-y‖ ^ 2 / (c ^ 2 * ‖x-y‖ ^ 2) * c = 1 by
    field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)], one_smul,
    sub_sub_cancel]
end
end PolarHeat
