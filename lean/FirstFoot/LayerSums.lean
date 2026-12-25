/-
Strip the outer pair from a block and retain the change of baseline.
-/
import FirstFoot.Blocks

open Finset

namespace HeatKernel.FirstFoot
noncomputable section

namespace Layers

def mirror (n i : ℕ) := n-2-i

def mass (n : ℕ) (b : ℕ → ℝ) (i : ℕ) :=
  ∑ k ∈ Ico i (mirror n i+1), b k

def change (n : ℕ) (A : ℕ → ℝ) (i : ℕ) :=
  A (mirror n (i+1))-A (mirror n i)

def budget (n : ℕ) (A b : ℕ → ℝ) (i : ℕ) :=
  change n A i * mass n b (i+1)

def pair (n : ℕ) (A b : ℕ → ℝ) (i : ℕ) :=
  (A (mirror n i)-A i)*b i

def margin (n : ℕ) (A b : ℕ → ℝ) (i : ℕ) :=
  mass n (fun k => A k*b k) i - A (mirror n i)*mass n b i

variable {n h i j : ℕ} {A b : ℕ → ℝ}

theorem next_mirror (hi : i < h) (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) :
    mirror n (i+1)+1 = mirror n i := by
  unfold mirror; omega

theorem larger (hi : i < h) (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (b : ℕ → ℝ) :
    mass n b i = b i + mass n b (i+1) + b (mirror n i) := by
  have hm : i+1 ≤ mirror n i := by unfold mirror; omega
  rw [mass,mass,next_mirror hi hh, sum_Ico_succ_top (by omega),
    sum_Ico_eq_sub _ (by omega), sum_Ico_eq_sub _ hm,sum_range_succ b i]
  ring

theorem layer_step (hi : i < h) (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (A b : ℕ → ℝ) :
    margin n A b (i+1) - margin n A b i = pair n A b i - budget n A b i := by
  rw [margin,margin,larger hi hh (fun k => A k*b k),larger hi hh b]
  unfold pair budget change
  ring

theorem telescope (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (A b : ℕ → ℝ) :
    margin n A b h-margin n A b 0 =
    (∑ i ∈ range h, pair n A b i) - ∑ i ∈ range h, budget n A b i := by
  rw [← sum_range_sub,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => layer_step (mem_range.mp hi) hh A b

theorem terminal (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (A b : ℕ → ℝ) :
    margin n A b h = (A h-A (mirror n h))*b h := by
  have he : mirror n h = h ∨ mirror n h = h+1 := by unfold mirror;omega
  unfold margin mass
  rcases he with he|he
  · rw [he]
    simp
  · rw [he]
    simp only [sum_Ico_eq_sub _ (show h ≤ h+1+1 by omega),sum_range_succ]
    ring

end Layers

end
end HeatKernel.FirstFoot
