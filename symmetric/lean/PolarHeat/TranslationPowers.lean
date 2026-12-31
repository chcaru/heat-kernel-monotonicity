/-
Along the powers of a translation every squared distance is exactly quadratic.
-/
import PolarHeat.TranslationDifference

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace Hadamard
variable {D : ℝ} {f : A ≃ᵢ A} {x y z q : A} {t : ℝ}

variable (h : Comparison A) (w : Shift f D)
include h w

lemma Shift.slope_power (x y : A) (n : ℕ) :
    slope f D x (f^[n] y) = slope f D x y + n*D^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',w.increment h,ih,Nat.cast_succ]
    ring

lemma Shift.distance_power (x y : A) (n : ℕ) :
    dist x (f^[n] y)^2 = dist x y^2 + 2*n*slope f D x y + n^2*D^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := w.slope_power h x y n
    rw [slope] at e
    rw [iterate_succ_apply',Nat.cast_succ]
    linarith only [ih,e]

omit h w in
lemma power_dist (f : A ≃ᵢ A) (y z : A) (n : ℕ) :
    dist (f^[n] y) (f^[n] z) = dist y z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',f.dist_eq,ih]

omit h w in
lemma slope_le {a b c : ℝ} (p : ∀ n : ℕ, (n:ℝ) * (a-b) ≤ c) : a ≤ b := by
  by_contra! u
  obtain ⟨n,hn⟩ := exists_nat_gt (c/(a-b))
  exact ((div_lt_iff₀ (sub_pos.mpr u)).mp hn).not_ge (p n)

end Hadamard

end
end PolarHeat.Riemann
