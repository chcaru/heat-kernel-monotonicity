/-
Assembling trace-zero coordinates and the two sharp partial sums in dimension six.
-/
import PolarHeat.SixTriples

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

def assemble (e : Fin n → V) (a : Fin n → ℝ) := ∑ i, a i • e i

lemma Frame.coordinates (h : Frame r e) {a : Fin n → ℝ} (ha : ∑ i, a i = 0) (k : Fin n) :
    atIndex r e (assemble e a) k = a k := by
  rw [atIndex,assemble,inner_sum]
  have he (i) : ⟪rescale r (e k),a i • e i⟫ = a i * atIndex r e (e i) k :=
    real_inner_smul_right ..
  simp [he,h.gram,mul_sub,sum_sub_distrib,← sum_mul,ha]

namespace Six

def values (i : Fin 6) := (digits i:ℝ)/6

theorem centered : ∑ i, values i = 0 := by
  simp only [values,← sum_div,← Int.cast_sum,total_digits,Int.cast_zero,zero_div]

lemma sorted : Antitone values := fun _ _ h =>
  div_le_div_of_nonneg_right (Int.cast_le.mpr (ordered h)) (by norm_num)

theorem sums (b : Fin 6) (hb : 0 < b.val) (hc : 2 ∣ b.val) :
    ∑ i ∈ Iio b, values i = (b.val:ℝ)*(6-b.val)/12 := by
  have he : ∑ i ∈ Iio b, digits i = 4 := by
    revert b
    decide +kernel
  have hh : b = 2 ∨ b = 4 := by omega
  rw [show (∑ i ∈ Iio b, values i) = ((∑ i ∈ Iio b, digits i):ℤ)/ (6:ℝ) by
    simp [values,sum_div],he]
  rcases hh with rfl|rfl <;> norm_num

end Six
end
end PolarHeat.TypeA
