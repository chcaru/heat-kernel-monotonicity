/-
The primitive and its derivative are fixed by the input coefficients.
-/
import FirstFoot.ContourAnalytic
import FirstFoot.ContourCoefficient
import FirstFoot.Deformation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

open Laurent

def anti (f : ℤ → ℝ) (k : ℤ) := f k/(k:ℝ)

theorem cancel {f : ℤ → ℝ} (h : f 0 = 0) : D (anti f) = f := by
  funext k
  rcases eq_or_ne k 0 with he|he
  · simp [he,D,h]
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast he
  rw [D,anti,mul_div_cancel₀ _ hn]

theorem anti_rapid {f : ℤ → ℝ} (h : Rapid f) : Rapid (anti f) := by
  intro x
  refine Summable.of_norm_bounded (h x).abs fun k => ?_
  rw [Real.norm_eq_abs,stretch,anti,← mul_div_assoc,abs_div]
  by_cases hk : k = 0
  · simp [hk]
  refine div_le_self (abs_nonneg _) ?_
  have hb : (1:ℤ) ≤ |k| := by have := abs_pos.mpr hk; omega
  exact_mod_cast hb

def field (c : ℝ) (B : ℤ → ℝ) (z : ℂ) := -series c (twist B) z

def potential (c : ℝ) (B : ℤ → ℝ) (z : ℂ) := -series c (anti (twist B)) z

theorem central (c : ℝ) (B : ℤ → ℝ) (t : ℝ) :
    field c B (pt c t) = -fourier (twist B) t := by
  rw [field,expand,sub_self]
  rw [show stretch 0 (twist B) = twist B by funext k; simp [stretch] ]

theorem rapid {P : ℤ → ℝ} (A : Deformation P) : Rapid (twist A.B) := by
  intro x
  obtain ⟨u,hu,hb⟩ := A.bound x
  rw [← twist_stretch]
  exact Summable.of_norm_bounded hu fun k => (hb k 0 A.here).1

variable {P : ℤ → ℝ} (A : Deformation P) (c : ℝ)

theorem gradient (z : ℂ) : HasDerivAt (potential c A.B) (field c A.B z) z := by
  have he := cancel (f := twist A.B) (by simp [twist,A.zero])
  have hd := differentiated (anti_rapid (rapid A)) (by rw [he]; exact rapid A) c z
  rw [he] at hd
  exact hd.neg

theorem boundary (z : ℂ) (hz : z.im = 0 ∨ z.im = π) :
    (field c A.B z).im = 0 ∧ (potential c A.B z).im = 0 := by
  simp [field,potential,real_edges (rapid A) z hz,real_edges (anti_rapid (rapid A)) z hz]

theorem graph {x : ℝ → ℝ} (hc : ContinuousOn x (Icc 0 π))
    (hd : ∀ t ∈ Ioo 0 π, DifferentiableAt ℝ x t)
    (hl : ∀ t ∈ Ioo 0 π, (potential c A.B (pt (x t) t)).im = 0)
    (hu : ∀ t ∈ Ioo 0 π, 0 < (field c A.B (pt (x t) t)).im) :
    Graph (potential c A.B) (field c A.B) x :=
  ⟨gradient A c,fun z hz => (boundary A c z hz).1,hc,hd,hl,hu⟩

end Contour

end
end HeatKernel.FirstFoot
