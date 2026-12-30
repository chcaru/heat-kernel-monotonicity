/-
Exact strict inequalities for the small and large degrees, including the borderline sizes.
-/
import PolarHeat.SingleCandidates

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

lemma SmallDegree.shift (h : SmallDegree n d) (hn : 4 ≤ n) : 0 < d ∧ 2*d ≤ n := by
  unfold SmallDegree at h
  omega

lemma SmallDegree.less (h : SmallDegree n d) (hn : 4 ≤ n) (hr : 0 < r) (hm : 0 ≤ m) :
    single n r m d < highest n r m := by
  have hp : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n:ℝ) := by linarith
  rw [single,highest,div_lt_div_iff_of_pos_right hr]
  rcases h with rfl|rfl|⟨rfl,rfl⟩
  · push_cast
    field_simp
    nlinarith [mul_nonneg (by nlinarith : (0:ℝ) ≤ (n-1:ℝ)*n) hm]
  · push_cast
    field_simp
    nlinarith
  norm_num
  linarith

lemma LargeDegree.wide (h : LargeDegree n d) (hw : 2*d ≤ n) :
    2*(n:ℝ) ≤ d*(n-d:ℝ) := by
  rcases h with ⟨rfl,hn⟩|hd
  · have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  have h₁ : 2*(d:ℝ) ≤ n := by exact_mod_cast hw
  have h₂ : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  nlinarith

lemma LargeDegree.less (h : LargeDegree n d) (hw : 2*d ≤ n) (hr : 0 < r) (hm : 0 < m) :
    highest n r m < single n r m d := by
  have ht := h.wide hw
  have hn : (0:ℝ) < n := by
    unfold LargeDegree at h
    exact_mod_cast (show 0 < n by omega)
  have ha : (2:ℝ) ≤ d*(n-d:ℝ) * (1/n) := by rw [← mul_div_assoc,mul_one,le_div_iff₀ hn]; exact ht
  rw [highest,single,div_lt_div_iff_of_pos_right hr,mul_add]
  nlinarith only [ha,hm,mul_le_mul_of_nonneg_right ht hm.le]

end
end PolarHeat.TypeA
