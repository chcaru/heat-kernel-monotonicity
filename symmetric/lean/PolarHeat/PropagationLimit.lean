/-
Apply comparison at arbitrarily small starting times with a vanishing positive gradient bound.
-/
import PolarHeat.PolarEquation

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {G : ℝ → V → ℝ} {t δ : ℝ} {P : Set V}

lemma Equation.flow (h : Equation F R G)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1}) (hδ : 0 < δ) :
    Flow F R (shifted G δ) := by
  have hs := smooth_shift hu hδ
  refine ⟨hs,?_,h.regular,?_⟩
  · rintro i ⟨s,y⟩ hy
    rw [slice_grad hs]
    exact h.normal _ (shiftTime_pos hδ s) i _ hy
  rintro ⟨s,y⟩ ht hx
  rw [slice_generator hs s (fun i => h.regular i y hx)]
  have hd := (h.heat _ (shiftTime_pos hδ s) y hx).comp s (shiftTime_deriv hδ ht)
  rw [mul_one] at hd
  exact (slice_time hs s y).unique hd

def InitialBound (F : Set (Mirror V)) (P : Set V) (G : ℝ → V → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ y ∈ region F, ∀ q ∈ unitPart P, fderiv ℝ (G t) y q ≤ ε

theorem Equation.nonpos (h : Equation F R G)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1}) (A : Admissible F P R)
    (h0 : InitialBound F P G) (ht : 0 < t) (hx : x ∈ region F) (hp : p ∈ P) :
    fderiv ℝ (G t) x p ≤ 0 := by
  by_cases hn : p = 0
  · simp [hn]
  let q := ‖p‖⁻¹ • p
  have hq : q ∈ unitPart P := A.cone.rescale hp
  have he (ε : ℝ) (hε : 0 < ε) : fderiv ℝ (G t) x q ≤ ε := by
    obtain ⟨δ,hb,hδ,hdt⟩ := ((h0 ε hε).and
      (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < t from Ioo_mem_nhdsGT ht)).exists
    have hf := h.flow hu hδ
    have hs (s : ℝ) (_ : 0 < s) : Symmetric F (shifted G δ) s :=
      h.mirror _ (shiftTime_pos hδ s)
    have hd (s : ℝ) (y v : V) :
        grad (shifted G δ) (s,y) v = fderiv ℝ (G (shiftTime δ s)) y v :=
      slice_grad hf.smooth _ _ _
    have hh (y : V) (hy : y ∈ region F) (v : V) (hv : v ∈ unitPart P) :
        grad (shifted G δ) (0,y) v ≤ ε := by
      rw [hd,shiftTime_eq hδ le_rfl,add_zero]
      exact hb _ hy _ hv
    have hg := propagation hε.le A hf hs hh (sub_pos.mpr hdt) hx hq
    rwa [hd,shiftTime_eq hδ (sub_pos.mpr hdt).le,add_sub_cancel] at hg
  have hb : fderiv ℝ (G t) x q ≤ 0 := by
    by_contra! h'
    exact (half_lt_self h').not_ge (he _ (half_pos h'))
  rw [show q = _ from rfl,map_smul,smul_eq_mul] at hb
  exact nonpos_of_mul_nonpos_right hb (inv_pos.mpr (norm_pos_iff.mpr hn))
end
end PolarHeat.PDE
