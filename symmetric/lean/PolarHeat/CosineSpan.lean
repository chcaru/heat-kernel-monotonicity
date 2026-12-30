/-
Each multiple-angle cosine lies in the span of zonal functions of its own parity.
-/
import PolarHeat.ZonalShiftWeights

open Finset Real Filter
open scoped Topology ContDiff
namespace PolarHeat.ClassicalType.Spheres
noncomputable section

variable {s t : ℝ} {j k : ℕ}

theorem triple (k : ℕ) (t : ℝ) :
    cos (((k+2:ℕ):ℝ)*t) =
      2 * cos (((k+1:ℕ):ℝ)*t) * cos t - cos ((k:ℝ)*t) := by
  have he := cos_add_cos (((k+2:ℕ):ℝ)*t) ((k:ℝ)*t)
  push_cast at he ⊢
  rw [show (((k:ℝ)+2)*t+k*t)/2 = (k+1)*t by ring,
    show (((k:ℝ)+2)*t-k*t)/2 = t by ring] at he
  linarith

theorem cosine_span {X : Type} (hs : 0 < s) (a : X → ℝ) (P : Submodule ℝ (X → ℝ))
    (b : X → ℝ) (j : ℕ)
    (h : ∀ k : ℕ, k % 2 = j % 2 → (fun x => zonal s k (a x) * b x) ∈ P) :
    (fun x => cos ((j:ℝ)*a x) * b x) ∈ P := by
  induction j using Nat.twoStepInduction generalizing b with
  | zero => simpa using h 0 rfl
  | one => simpa using h 1 rfl
  | more j g l =>
    have u := g b (fun k hk => h k (by omega))
    have v : (fun x => cos (((j+1:ℕ):ℝ)*a x) * (cos (a x)*b x)) ∈ P := by
      apply l
      intro k hk
      by_cases e : k = 0
      · subst k
        simpa using h 1 (by omega)
      have w := P.smul_mem (down s k) (h (k-1) (by omega))
      have w' := P.smul_mem (up s k) (h (k+1) (by omega))
      convert P.add_mem w' w using 1
      ext1 x
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination b x * split_cos hs k (a x)
    convert P.sub_mem (P.smul_mem (2:ℝ) v) u using 1
    ext1 x
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [triple]
    ring

end
end PolarHeat.ClassicalType.Spheres
