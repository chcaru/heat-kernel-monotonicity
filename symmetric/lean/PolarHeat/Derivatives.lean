/-
Directional derivatives in space-time. The line tests include
the maximum principle at a terminal time.
-/
import PolarHeat.Maximum
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (v : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x v

variable {f : E → ℝ}

lemma smoothD (h : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (D v f) :=
  (h.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

lemma DD (h : ContDiff ℝ ∞ f) (x v w : E) :
    D v (D w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have hm := h.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hd := (hm.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x (𝕜 := ℝ))
  unfold D
  rw [hd.fderiv]
  simp

lemma commute (h : ContDiff ℝ ∞ f) (v w : E) : D v (D w f) = D w (D v f) := by
  funext x
  rw [DD h, DD h]
  exact (h.contDiffAt.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq v w

lemma commute_sq (h : ContDiff ℝ ∞ f) (v w : E) :
    D v (D w (D w f)) = D w (D w (D v f)) := by
  rw [commute (smoothD h w), commute h v w]

lemma on_line (h : ContDiff ℝ ∞ f) (x v : E) (a : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (D v f (x + a • v)) a :=
  (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
    (by simpa using ((hasDerivAt_id' a).smul_const v).const_add x)

lemma at_zero (h : ContDiff ℝ ∞ f) (x v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (D v f x) 0 := by
  simpa only [zero_smul, add_zero] using on_line h x v 0

lemma spatial_max (h : ContDiff ℝ ∞ f) (x v : E)
    (hm : IsLocalMax (fun a : ℝ => f (x + a • v)) 0) :
    D v f x = 0 ∧ D v (D v f) x ≤ 0 :=
  ⟨hm.hasDerivAt_eq_zero (at_zero h x v), second_nonpos (g := fun a : ℝ => D v f (x + a • v))
    (Eventually.of_forall (on_line h x v)) (at_zero (smoothD h v) x v) hm⟩
end
end PolarHeat.PDE
