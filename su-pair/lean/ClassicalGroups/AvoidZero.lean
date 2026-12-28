/-
Small periodic perturbations avoiding zero, using real polynomial approximation in one coordinate.
-/
import ClassicalGroups.ColumnSwap

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open scoped Matrix.Norms.L2Operator ComplexConjugate unitInterval
open Matrix

variable {n : ℕ} {x y : Fin n → ℂ}

theorem avoid_finite {s : Set ℝ} (h : s.Finite) :
    ∃ x : ℝ, (0 < x ∧ x < 1/8) ∧ x ∉ s := by
  by_contra! hx
  exact (Set.Ioo_infinite (by norm_num : (0:ℝ) < 1/8))
    (h.subset fun x hx' => hx x hx')

theorem real_approx {f : I → ℝ} (hf : Continuous f) (he : f 0 = f 1) :
    ∃ p : Polynomial ℝ, p ≠ 0 ∧ p.eval 0 = p.eval 1 ∧
      ∀ t : I, |p.eval t.val - f t| < 1/2 := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 ⟨f,hf⟩ (1/8) (by norm_num)
  have h (t : I) : |p.eval t.val - f t| < 1/8 := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousMap.norm_lt_iff _ (by norm_num : (0:ℝ) < 1/8)).mp hp t
  let a := p.eval 1-p.eval 0
  have ha : |a| < 1/4 := by
    have h1 := abs_lt.mp (h 1)
    have h0 := abs_lt.mp (h 0)
    rw [he] at h0
    simp only [show (0 : I).val = 0 from rfl,show (1 : I).val = 1 from rfl] at h0 h1
    unfold a
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨c,⟨hc,hc'⟩,hh⟩ := avoid_finite (Set.finite_singleton (-p.eval 0))
  let P := p-Polynomial.C a*Polynomial.X+Polynomial.C c
  have hP (x) : P.eval x = p.eval x-a*x+c := by simp [P]
  refine ⟨P,?_,?_,fun t => ?_⟩
  · intro hz
    have hq := hP 0
    simp [hz] at hq
    exact hh (show c = -p.eval 0 by linarith)
  · rw [hP,hP]
    unfold a
    ring
  rw [hP,abs_lt]
  have ht := abs_lt.mp (h t)
  have hle : |a*t.val| < 1/4 := by
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) t.property.2) ha
  have := abs_lt.mp hle
  constructor <;> linarith

theorem move_complex {f : I → ℂ} (hf : Continuous f) (he : f 0 = f 1) :
    ∃ g : I → ℂ, Continuous g ∧ g 0 = g 1 ∧
      ∀ t, g t ≠ 0 ∧ ‖g t - f t‖ < 1 := by
  obtain ⟨p,hp,hq,hl⟩ := real_approx (f := fun t => (f t).re) (by fun_prop) (by rw [he])
  have hs : {t : I | p.IsRoot t.val}.Finite :=
    (Polynomial.finite_setOf_isRoot hp).preimage Subtype.val_injective.injOn
  obtain ⟨c,⟨h0,h1⟩,hc⟩ := avoid_finite (hs.image (fun t => -(f t).im))
  let g (t : I) := Complex.ofReal (p.eval t.val) + ((f t).im+c : ℝ)*Complex.I
  have gr (t) : (g t).re = p.eval t.val := by simp [g]
  have gi (t) : (g t).im = (f t).im+c := by simp [g]
  refine ⟨g,?_,?_,fun t => ⟨?_,?_⟩⟩
  · have hp' := p.continuous.comp (continuous_subtype_val (p := fun x => x ∈ Set.Icc (0:ℝ) 1))
    unfold Function.comp at hp'
    unfold g;fun_prop
  · simp [g,he,hq]
  · intro hz
    apply hc
    refine ⟨t,show p.eval t.val = 0 from by rw [← gr,hz,Complex.zero_re],?_⟩
    have := gi t
    rw [hz,Complex.zero_im] at this
    linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [Complex.sub_re,Complex.sub_im,gr,gi,add_sub_cancel_left,abs_of_pos h0]
  linarith [show |p.eval t.val-(f t).re| < 1/2 from hl t]
end
end HeatKernel.FirstFoot.Cover
