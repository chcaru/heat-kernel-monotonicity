/-
Retain the gain from a selected source to the left of the two targets.
-/
import FirstFoot.GapStiff

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace GapOrder

variable {d : ℝ} {i j k : ℤ} {X Y : ℤ → ℝ}

def gain (X : ℤ → ℝ) (i j k : ℤ) (u : ℝ) :=
  drop (X i-X k) u - drop (X j-X k) u

def remainder (X Y : ℤ → ℝ) (d : ℝ) (i j k : ℤ) :=
  kick X Y i k - kick X Y j k +
    (cap d i k+cap d j k)*(step X Y j-step X Y i)

theorem kick_left (X Y : ℤ → ℝ) (i k : ℤ) :
    kick X Y i k = drop (X i-X k) (step X Y i-step X Y k) := by
  rw [kick,← neg_sub (Y i) (Y k),← neg_sub (X i) (X k),force_neg,force_neg,drop,
    show X i-X k+(step X Y i-step X Y k) = Y i-Y k by unfold step;ring]
  ring

theorem kick_right (X Y : ℤ → ℝ) (i k : ℤ) :
    kick X Y i k = -drop (X k-X i) (step X Y k-step X Y i) := by
  rw [kick,drop,
    show X k-X i+(step X Y k-step X Y i) = Y k-Y i by unfold step;ring]
  ring

theorem gain_bound (hd : 0 < d) (hs : Separated X d) (hx : StrictMono X)
    (hm : Monotone (step X Y)) (hij : i < j) (hk : k < i) :
    gain X i j k (step X Y i-step X Y k) ≤ remainder X Y d i j k := by
  have h := drop_cap hd hs hx (hk.trans hij)
    (sub_nonneg.mpr (hm hk.le)) (sub_le_sub (hm hij.le) (le_refl (step X Y k)))
    (le_refl _)
  rw [cap_eq d k j] at h
  rw [gain, remainder, kick_left, kick_left]
  linarith only [h,mul_nonneg (cap_pos d i k).le (sub_nonneg.mpr (hm hij.le))]

theorem far_right (hd : 0 < d) (hs : Separated X d) (hx : StrictMono X)
    (hm : Monotone (step X Y)) (hij : i < j) (hk : j < k) :
    0 ≤ remainder X Y d i j k := by
  have h := drop_cap hd hs hx (hij.trans hk)
    (sub_nonneg.mpr (hm hk.le)) (sub_le_sub (le_refl (step X Y k)) (hm hij.le))
    (le_refl _)
  have hf : drop (X k-X i) (step X Y k-step X Y j) ≤
      drop (X k-X j) (step X Y k-step X Y j) :=
    Pressure.frozen (sub_pos.mpr (hx hk)) (sub_le_sub le_rfl (hx hij).le)
      (sub_nonneg.mpr (hm hk.le))
  rw [remainder, kick_right, kick_right]
  linarith only [h,hf,mul_nonneg (cap_pos d j k).le (sub_nonneg.mpr (hm hij.le))]

end GapOrder

end
end HeatKernel.FirstFoot
