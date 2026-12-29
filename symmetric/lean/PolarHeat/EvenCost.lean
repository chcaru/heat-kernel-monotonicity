/-
Strict coordinate monotonicity of the even-lattice dispersion.
-/
import PolarHeat.SignedFoot
import PolarHeat.WaveTerm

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


def price (m s : ℝ) (a : Fin (n+1) → ℝ) :=
  (∑ i,a i ^ 2) + s/2 * (∑ i,a i) +
    m/2 * ∑ i, ∑ j, if i = j then 0 else max (a i) (a j)

def unit (i : Fin (n+1)) (j : Fin (n+1)) : ℝ := if i = j then 1 else 0

def vectorPrice (n : ℕ) (m s : ℝ) := 1 + n*m + s/2

def halfPrice (n : ℕ) (m s : ℝ) := ((n:ℝ)+1)*(1+n*m+s)/4

lemma price_mono {a b : Fin (n+1) → ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (ha : ∀ i, 0 ≤ a i)
    (h : a ≤ b) : price m s a ≤ price m s b ∧ (price m s a = price m s b → a = b) := by
  have hp := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => h i)
    (show 0 ≤ s / 2 by positivity)
  have hq : m/2 * (∑ i, ∑ j, if i = j then 0 else max (a i) (a j)) ≤
      m/2 * (∑ i, ∑ j, if i = j then 0 else max (b i) (b j)) := by
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
      (by positivity)
    split
    · exact le_rfl
    exact max_le_max (h _) (h _)
  have he (i) (_ : i ∈ univ) := pow_le_pow_left₀ (ha i) (h i) 2
  refine ⟨add_le_add (add_le_add (sum_le_sum he) hp) hq,fun hg => ?_⟩
  unfold price at hg
  have hf : ∑ i, a i ^ 2 = ∑ i, b i ^ 2 := by linarith [sum_le_sum he]
  ext1 i
  exact (sq_eq_sq₀ (ha _) ((ha i).trans (h i))).mp
    ((sum_eq_sum_iff_of_le he).mp hf i (mem_univ i))

lemma price_unit (i : Fin (n+1)) : price m s (unit i) = vectorPrice n m s := by
  have he (j k) : (if j = k then 0 else max (unit i j) (unit i k)) =
      unit i j + unit i k - (if j = k then 2*unit i j else 0) := by
    unfold unit
    rcases eq_or_ne j k with rfl|h
    · rw [if_pos rfl,if_pos rfl];ring
    split_ifs <;> first | norm_num;done | grind
  have hs : ∑ j,unit i j = 1 := by simp [unit]
  have ht : ∑ j,unit i j ^ 2 = 1 := by simp [unit,ite_pow]
  simp_rw [price,he,sum_sub_distrib,sum_add_distrib,hs,ht]
  simp [← mul_sum,hs,vectorPrice]
  ring

lemma price_half : price m s (fun _ : Fin (n+1) => 1/2) = halfPrice n m s := by
  have he (i j : Fin (n+1)) : (if i = j then (0:ℝ) else max (1/2) (1/2)) =
      1/2 - (if i = j then 1/2 else 0) := by split <;> simp_all
  simp_rw [price,he,sum_sub_distrib]
  simp [halfPrice]
  ring
end
end PolarHeat.ClassicalType
