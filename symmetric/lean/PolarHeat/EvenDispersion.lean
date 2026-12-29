/-
Absolute coordinates and the vector versus spin energy comparison for types B and D.
-/
import PolarHeat.EvenCost

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic


def magnitude (f : Fin (n+1) → V) (x : V) (i) := |⟪x,f i⟫|

structure Weights (r m s : ℝ) (f : Fin (n+1) → V) (R : ι → Factor V) : Prop
    extends Chart r f where
  short : 0 ≤ s
  middle : 0 ≤ m
  rows : Rows R (rescale r ∘ f) s 0 m

lemma abs_pair (a b : ℝ) : |a-b|+|a+b| = 2*max |a| |b| := by
  simp only [abs_eq_max_neg]
  grind

namespace Weights
variable (h : Weights r m s f R)
include h

lemma formula (x : V) : r * energy R x = price m s (magnitude f x) := by
  have h₀ : r * ‖x‖^2 = ∑ i, magnitude f x i ^2 := by
    rw [h.squares]
    simp_rw [magnitude,sq_abs,real_inner_comm _ x,h.value,mul_pow,← mul_sum]
    ring
  have hw (i) : r*|⟪x,(rescale r ∘ f) i⟫| = magnitude f x i := by
    rw [Function.comp_apply,rescale,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr h.positive),
      mul_inv_cancel_left₀ h.positive.ne',magnitude]
  have hp (i j) : r * (if i = j then 0 else pair (fun a => |⟪x,a⟫|) ((rescale r ∘ f) i)
      ((rescale r ∘ f) j)) = 2 * (if i = j then 0 else max (magnitude f x i) (magnitude f x j)) := by
    split
    · simp
    rw [pair,inner_sub_right,inner_add_right,abs_pair,mul_left_comm,mul_max_of_nonneg
      _ _ h.positive.le,hw,hw]
  have ht := h.rows (fun a => |⟪x,a⟫|) (fun x => by simp)
  rw [split_energy,linearCost,ht,mul_add,h₀,price]
  rw [zero_mul,add_zero,← mul_div_assoc,mul_add,mul_left_comm r s,mul_left_comm r (m/2)]
  simp_rw [mul_sum,hw,hp]
  simp only [← mul_sum]
  ring

end Weights

lemma Chart.coordinate_ext (h : Chart r f) (he : ∀ i, ⟪x,f i⟫ = ⟪y,f i⟫) : x = y := by
  apply h.ext
  intro i
  rw [entry,entry,Square.coord,Square.coord,real_inner_comm x,real_inner_comm y,he]

lemma Chart.unit_of (h : Chart r f) (hi : magnitude f x = unit i) :
    x = rescale r (f i) ∨ x = -rescale r (f i) := by
  have hb (j) : |⟪x,f j⟫| = |⟪rescale r (f i),f j⟫| := by
    rw [← magnitude,hi,unit,h.dual]; split <;> norm_num
  have ha (j) (hj : i ≠ j) : ⟪x,f j⟫ = 0 := by
    rw [← abs_eq_zero,← magnitude,hi,unit,if_neg hj]
  rcases eq_or_eq_neg_of_abs_eq (hb i) with he|he
  · left
    apply h.coordinate_ext
    intro j
    rcases eq_or_ne i j with rfl|hj
    · simpa [h.dual] using he
    rw [ha _ hj,h.dual,if_neg hj]
  right
  apply h.coordinate_ext
  intro j
  rw [inner_neg_left]
  rcases eq_or_ne i j with rfl|hj
  · simpa [h.dual] using he
  rw [ha _ hj,h.dual,if_neg hj,neg_zero]

lemma abs_lower (hb : ∃ b : ℤ, (2:ℝ)*s = b) (hn : ¬∃ b : ℤ, s = b) : 1/2 ≤ |s| := by
  obtain ⟨b,hb⟩ := hb
  have hh : b ≠ 0 := by rintro rfl;exact hn ⟨0,by push_cast at *;linarith⟩
  have he : 1 ≤ |b| := by have := abs_pos.mpr hh;omega
  have he' : (1:ℝ) ≤ |(b:ℝ)| := by exact_mod_cast he
  rw [← hb,abs_mul,abs_of_pos two_pos] at he'
  linarith

lemma Chart.compare (h : Chart r f) (hx : integerOn (even f) x) (hn : x ≠ 0) :
    (∃ i, unit i ≤ magnitude f x) ∨ (fun _ => 1/2 : Fin (n+1) → ℝ) ≤ magnitude f x := by
  by_cases he : ∃ i, ∃ b : ℤ, ⟪x,f i⟫ = b
  · left
    obtain ⟨i,b,hb⟩ := he
    have hi : ∃ j, ⟪x,f j⟫ ≠ 0 := by
      by_contra! he
      exact hn (h.coordinate_ext fun j => by simp [he])
    obtain ⟨j,hj⟩ := hi
    obtain ⟨a,ha⟩ := hx _ (diff_mem f j i)
    rw [inner_sub_right,hb] at ha
    have hz : ⟪x,f j⟫ = ((a+b:ℤ):ℝ) := by push_cast;linarith
    have hne : a+b ≠ 0 := by exact_mod_cast (hz ▸ hj : ((a+b:ℤ):ℝ) ≠ 0)
    refine ⟨j,fun k => ?_⟩
    unfold unit magnitude
    split
    next hk =>
      rw [← hk,hz]
      have hle : 1 ≤ |a+b| := by have := abs_pos.mpr hne; omega
      rw [← Int.cast_abs]
      simpa using (Int.cast_le (R := ℝ)).mpr hle
    exact abs_nonneg _
  right
  intro i
  apply abs_lower _ (fun h => he ⟨i,h⟩)
  obtain ⟨b,hb⟩ := hx _ (sum_mem f i i)
  exact ⟨b,by rw [inner_add_right] at hb;linarith⟩
end
end PolarHeat.ClassicalType
