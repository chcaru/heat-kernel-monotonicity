/-
Exact trigonometric test, excluding precisely the obstructing angle for the degree-two derivative.
-/
import PolarHeat.CyclicTrack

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

lemma turns (hn : 4 ≤ n) :
    (1-n:ℝ)*middlePoint n = -1 ∧
    (2-n:ℝ)*middlePoint n = middlePoint n-1 ∧
    n*middlePoint n = middlePoint n+1 := by
  have h₁ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n:ℝ)-1 ≠ 0 := by linarith
  have he : (1-n:ℝ)*middlePoint n = -1 := by unfold middlePoint;field_simp;ring
  exact ⟨he,by linarith,by linarith⟩

lemma angle_range (hn : 4 ≤ n) : 2*π*middlePoint n ∈ Set.Ioo 0 π := by
  have h₁ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 < (n:ℝ)-1 := by linarith
  rw [middlePoint,← mul_div_assoc,mul_one]
  exact ⟨by positivity,(div_lt_iff₀ h₂).mpr (by nlinarith [pi_pos])⟩

lemma angle_sin (hn : 4 ≤ n) : 0 < sin (2*π*middlePoint n) :=
  sin_pos_of_pos_of_lt_pi (angle_range hn).1 (angle_range hn).2

lemma angle_diff (hn : 4 ≤ n) (he : n ≠ 7) :
    sin (4*π*middlePoint n) - sin (2*π*middlePoint n) ≠ 0 := by
  let u := 2*π*middlePoint n
  have hh : 0 < sin u := angle_sin hn
  rw [show 4*π*middlePoint n = 2*u by unfold u;ring,sin_two_mul]
  intro h
  have hc : cos u = cos (π/3) := by
    rw [cos_pi_div_three]
    change 2*sin u*cos u - sin u = 0 at h
    apply mul_left_cancel₀ hh.ne'
    linarith
  have hx := angle_range hn
  have eq := strictAntiOn_cos.injOn ⟨hx.1.le,hx.2.le⟩
    (show π/3 ∈ Set.Icc 0 π by constructor <;> linarith [pi_pos]) hc
  have h₁ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 < (n:ℝ)-1 := by linarith
  unfold middlePoint at eq
  field_simp at eq
  apply he
  exact_mod_cast (show (n:ℝ) = 7 by nlinarith [pi_pos])

end
end PolarHeat.TypeA
