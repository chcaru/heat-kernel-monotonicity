/-
Propagation from an arbitrarily small pole neighborhood to the entire open triangle.
-/
import ClassicalGroups.Contact

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

variable {D : Front}

def Seed (a : ℝ) (D : Front) := ∀ x y, cell true x y → radius x y < D.r →
  ∀ i, D.c * slope i x y ≤ -dir i heat a x y

theorem start_bound (ha : 0 < a) (h : Seed a D) (i : Bool) (hi : inside x y) (hy : 0 ≤ y) :
    D.phi 0 x y * (exp (-(8/3)*a) * slope i x y) ≤ -dir i heat a x y := by
  have hc := inner_cell hi hy
  have hs : 0 ≤ slope i x y := by
    cases i; exact (k_control hc).1; exact (g_control hc).1
  rcases le_or_gt (D.phi 0 x y) 0 with h0|h0
  · apply le_trans (mul_nonpos_of_nonpos_of_nonneg h0 (by positivity))
    rw [neg_nonneg]
    cases i; exact (signs ha hi hy).2; exact (signs ha hi hy).1
  obtain ⟨hr,hb⟩ := D.base x y h0
  apply le_trans _ (h x y hc hr i)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right h0.le (exp_le_one_iff.mpr (by linarith))).trans hb) hs

theorem edges (ha : 0 < a) (h : Seed a D) (i : Bool) : Edges true (augmented D a i) := by
  refine ⟨fun x y hc => ?_,fun t x y _ h => aug_side _ _ _ _ h⟩
  by_cases hs : 3*y=x ∨ x=π
  · exact (aug_side _ _ _ _ hs).le
  have hi : inside x y := by
    simp only [inside,abs_of_nonneg hc.1]
    exact ⟨lt_of_le_of_ne hc.2.1 (fun h => hs (.inl h)),
      lt_of_le_of_ne hc.2.2.1 (fun h => hs (.inr h))⟩
  have h0 := start_bound ha h i hi hc.1
  simp only [augmented,later,model,start,max_self,add_zero]
  have hp := three_positive a hi
  linear_combination three a x y * h0

theorem finish (D : Front) (ha : 0 < a) (hi : inside x y) (hy : 0 ≤ y) (i : Bool)
    (hp : augmented D a i a x y ≤ 0) :
    D.floor a * exp (-(8/3)*(a+a)) * slope i x y ≤ -dir i heat (a+a) x y := by
  have hc := inner_cell hi hy
  have hs : 0 ≤ slope i x y := by
    cases i; exact (k_control hc).1; exact (g_control hc).1
  simp only [augmented,start,model,later,max_eq_left ha.le] at hp
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (D.lower a hc) (exp_pos _).le) hs)
  apply le_of_mul_le_mul_left _ (three_positive (a+a) hi)
  linarith

theorem strict_open (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, inside x y → 0 ≤ y →
      c*g x y ≤ -dx heat t x y ∧ c*k x y ≤ -dy heat t x y := by
  obtain ⟨a,ha,rfl⟩ : ∃ a : ℝ, 0 < a ∧ t = a+a := ⟨t/2,by positivity,by ring⟩
  obtain ⟨c,r,hc,hr,h⟩ := seed_estimate ha
  obtain ⟨D,hc',hr',hf⟩ := Front.find ha hc hr
  have h0 : Seed a D := by
    intro x y hx hs i
    rw [hr'] at hs
    rw [hc']
    cases i; exact (h x y hx hs).2; exact (h x y hx hs).1
  refine ⟨D.floor a * exp (-(8/3)*(a+a)),by positivity,fun x y hi hy => ?_⟩
  obtain ⟨hp,hq⟩ := nonpositive ha (aug_cont D ha true) (aug_cont D ha false)
    (edges ha h0 true) (edges ha h0 false) (fun r u v => aug_even D a r u v ha)
    (aug_axis D ha) (fun _ _ _ => no_first ha) (fun _ _ _ _ => no_second ha)
    (inner_cell hi hy)
  exact ⟨finish D ha hi hy true hp,finish D ha hi hy false hq⟩
end
end HeatKernel.FirstFoot.Triangle
