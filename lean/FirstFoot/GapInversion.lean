/-
Compare two ordered configurations by their displacements.
A most inverted pair has nonnegative relative acceleration,
term by term in the source label.
-/
import FirstFoot.GapWork
import FirstFoot.Periodize

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace GapOrder

def step (X Y : ℤ → ℝ) (i : ℤ) := Y i-X i

def kick (X Y : ℤ → ℝ) (i k : ℤ) := force (Y k-Y i)-force (X k-X i)

theorem outside {x y a b : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (ha : 0 ≤ a) (hab : b ≤ a) (hy : 0 < y+b) :
    force y-force (y+b) ≤ force x-force (x+a) := by
  apply le_trans _ (Pressure.frozen hx hxy ha)
  exact sub_le_sub le_rfl (force_anti hy (lt_of_lt_of_le hy (by linarith))
    (by linarith))

variable {X Y : ℤ → ℝ} {i j k : ℤ}

theorem before (hx : StrictMono X) (hy : StrictMono Y) (hij : i < j)
    (hk : k < i) (hi : step X Y k ≤ step X Y i) (hji : step X Y j ≤ step X Y i) :
    kick X Y j k ≤ kick X Y i k := by
  have he (l : ℤ) : X l-X k+(step X Y l-step X Y k) = Y l-Y k := by unfold step; ring
  have h := outside (sub_pos.mpr (hx hk)) (sub_le_sub (hx hij).le (le_refl (X k)))
    (sub_nonneg.mpr hi) (sub_le_sub hji (le_refl (step X Y k)))
    (by rw [he]; exact sub_pos.mpr (hy (hk.trans hij)))
  rw [he,he] at h
  unfold kick
  rw [← neg_sub (Y j) (Y k),← neg_sub (X j) (X k),← neg_sub (Y i) (Y k),
    ← neg_sub (X i) (X k), force_neg,force_neg,force_neg,force_neg]
  linarith only [h]

theorem after (hx : StrictMono X) (hy : StrictMono Y) (hij : i < j)
    (hk : j < k) (hj : step X Y j ≤ step X Y k) (hji : step X Y j ≤ step X Y i) :
    kick X Y j k ≤ kick X Y i k := by
  have he (l : ℤ) : X k-X l+(step X Y k-step X Y l) = Y k-Y l := by unfold step; ring
  have h := outside (sub_pos.mpr (hx hk)) (sub_le_sub le_rfl (hx hij).le)
    (sub_nonneg.mpr hj) (sub_le_sub le_rfl hji)
    (by rw [he]; exact sub_pos.mpr (hy (hij.trans hk)))
  rw [he,he] at h
  unfold kick
  linarith only [h]

theorem inside (hx : StrictMono X) (hy : StrictMono Y) (hik : i ≤ k)
    (hkj : k ≤ j) (hi : step X Y k ≤ step X Y i) (hj : step X Y j ≤ step X Y k) :
    kick X Y j k ≤ kick X Y i k := by
  apply le_trans (b := 0)
  · rcases hkj.eq_or_lt with rfl|h
    · simp [kick]
    rw [kick,← neg_sub (Y j),← neg_sub (X j),force_neg,force_neg]
    exact sub_nonpos.mpr (neg_le_neg (force_anti (sub_pos.mpr (hy h))
      (sub_pos.mpr (hx h)) (by unfold step at hj; linarith only [hj])))
  · rcases hik.eq_or_lt with rfl|h
    · simp [kick]
    exact sub_nonneg.mpr (force_anti (sub_pos.mpr (hy h)) (sub_pos.mpr (hx h))
      (by unfold step at hi; linarith only [hi]))

end GapOrder

end
end HeatKernel.FirstFoot
