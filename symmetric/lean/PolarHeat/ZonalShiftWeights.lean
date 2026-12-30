/-
Weights for multiplication by the first zonal function and the induced norm factors.
-/
import PolarHeat.ZonalRecurrence

open Finset Real Filter
open scoped Topology ContDiff
namespace PolarHeat.ClassicalType.Spheres
noncomputable section

variable {s t : ℝ} {j k : ℕ}

def up (s : ℝ) (j : ℕ) : ℝ := (j+s) / (2*j+s)
def down (s : ℝ) (j : ℕ) : ℝ := j / (2*j+s)

theorem up_pos (hs : 0 < s) (j : ℕ) : 0 < up s j := by unfold up; positivity

@[simp] lemma down_zero (s : ℝ) : down s 0 = 0 := by simp [down]
@[simp] lemma up_zero (hs : 0 < s) : up s 0 = 1 := by simp [up,hs.ne']

theorem split_cos (hs : 0 < s) (j : ℕ) (t : ℝ) :
    cos t * zonal s j t =
      up s j * zonal s (j+1) t + down s j * zonal s (j-1) t := by
  cases j with
  | zero => simp [up_zero hs]
  | succ k =>
    rw [Nat.add_sub_cancel,zonal.eq_3]
    dsimp only [up,down]
    push_cast
    field_simp
    ring

def massSq (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (down s (j+1) / up s j) * massSq s j

theorem mass_pos (hs : 0 < s) (j : ℕ) : 0 < massSq s j := by
  induction j with
  | zero => rw [massSq];exact one_pos
  | succ j ih =>
    rw [massSq]
    exact mul_pos (div_pos (by unfold down; positivity) (up_pos hs _)) ih

theorem balance (hs : 0 < s) (j : ℕ) :
    up s j * massSq s (j+1) = down s (j+1) * massSq s j := by
  rw [massSq,← mul_assoc,mul_div_cancel₀ _ (up_pos hs _).ne']

end
end PolarHeat.ClassicalType.Spheres
