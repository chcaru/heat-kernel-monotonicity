/-
Weak parabolic maximum principle on the compact group. The initial
data need only have nonnegative real part. No sign assumption is used
at positive times.
-/
import MatrixHeat.Minimum
import MatrixHeat.Flow

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

structure Solution (b : Fin n) (W : ℝ → Mat n → ℂ) : Prop where
  continuous : Continuous (fun p : ℝ × Mat n => W p.1 p.2)
  smooth : ∀ t, ContDiff ℝ 2 (W t)
  heat : ∀ t, 0 < t → ∀ g : SU n, HasDerivAt (fun r => W r g.val) (laplace b (W t) g.val) t

theorem Solution.nonneg {b : Fin n} {W : ℝ → Mat n → ℂ} (h : Solution b W)
    (hi : ∀ g : SU n, 0 ≤ (W 0 g.val).re) (ht : 0 < t) (g : SU n) :
    0 ≤ (W t g.val).re := by
  by_contra! hn
  letI : CompactSpace (SU n) := su_compact (by have := b.isLt; omega)
  let ε := -(W t g.val).re / (2*t)
  have he : 0 < ε := div_pos (neg_pos.mpr hn) (by positivity)
  let F := fun p : ℝ × SU n => (W p.1 p.2.val).re + ε * p.1
  have hf : Continuous F :=
    (Complex.continuous_re.comp (h.continuous.comp insert_cont)).add
      (continuous_const.mul continuous_fst)
  have htg : F (t,g) < 0 := by
    change (W t g.val).re + ε * t < 0
    have hx : ε * (2*t) = -(W t g.val).re := div_mul_cancel₀ _ (by positivity)
    linarith
  have hmem : (t,g) ∈ Set.Icc (0:ℝ) t ×ˢ (Set.univ : Set (SU n)) := ⟨⟨ht.le,le_rfl⟩,trivial⟩
  obtain ⟨⟨s,y⟩,hs,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨_,hmem⟩ hf.continuousOn
  have hsy : F (s,y) < 0 := (hm hmem).trans_lt htg
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1.1 ?_
    intro h0
    change 0 = s at h0
    subst s
    exact (hi y).not_gt (by simpa [F] using hsy)
  have hl : 0 ≤ (laplace b (W s) y.val).re := by
    apply laplace_min b (h.smooth s)
    intro z
    have hu : F (s,y) ≤ F (s,z) := hm ⟨hs.1,trivial⟩
    exact le_of_add_le_add_right hu
  have hd := (re_deriv (h.heat s hs0 y)).add ((hasDerivAt_id' s).const_mul ε)
  have hr := time_min hd hs0 (fun r hr => show F (s,y) ≤ F (r,y) from
    hm ⟨⟨hr.1,hr.2.trans hs.1.2⟩,trivial⟩)
  linarith

end
end HeatKernel.FirstFoot.MatrixHeat
