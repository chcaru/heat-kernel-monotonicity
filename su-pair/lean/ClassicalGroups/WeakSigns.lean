/-
Nonpositive angular derivatives of the actual kernel from positive polynomial tests, plus the reflection identities.
-/
import ClassicalGroups.TriangleSmooth

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

open MatrixHeat

theorem even_y (ht : 0 < t) (x y : ℝ) : heat t x y = heat t x (-y) :=
  mirror_density ht _ _

theorem even_x (ht : 0 < t) (x y : ℝ) : heat t x y = heat t (-x) y := by
  have h : triple (-x) y = triple x y ∘ Equiv.swap 0 2 := by
    funext i
    fin_cases i
    · change (-x+y)/(2*π) = (y-x)/(2*π); ring
    · rfl
    · change (y- -x)/(2*π) = (x+y)/(2*π); ring
  have h' := diag_perm (by decide) ht (triple_zero x y) (Equiv.swap 0 2)
  simp only [heat,kernel,Reduction.group,MatrixHeat.diag,h]
  exact h'.symm

theorem period_x (t x y : ℝ) : heat t (x+2*π) y = heat t x y := by
  have he : triple_reduction.group (x+2*π) y = triple_reduction.group x y := by
    apply Subtype.ext
    change point _ = point _
    unfold point
    apply congrArg Matrix.diagonal
    funext i
    apply Turns.same_phase.mpr
    fin_cases i
    · exact ⟨1,by simp [triple]; field_simp; ring⟩
    · exact ⟨0,by simp [triple]⟩
    · exact ⟨-1,by simp [triple]; field_simp; ring⟩
  simp only [heat,kernel,he]

theorem dy_zero (ht : 0 < t) (x : ℝ) : dy heat t x 0 = 0 :=
  zero_even (hdy ht x 0).differentiableAt fun y => (even_y ht _ y).symm

theorem dx_zero (ht : 0 < t) (y : ℝ) : dx heat t 0 y = 0 :=
  zero_even (hdx ht 0 y).differentiableAt fun x => (even_x ht x _).symm

theorem dx_pi (ht : 0 < t) (y : ℝ) : dx heat t π y = 0 := by
  have hd : HasDerivAt (fun x => heat t (π+x) y) (dx heat t π y) 0 := by
    have h := (hdx ht (π+0) y).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add π)
    rw [mul_one,add_zero] at h
    exact h
  rw [← hd.deriv]
  apply zero_even hd.differentiableAt
  intro x
  rw [even_x ht (π+x),← period_x t (-(π+x)),show -(π+x)+2*π = π + -x by ring]

theorem rectangle (ht : 0 < t) (hl : cell true a b) (hr : cell true x y)
    (hax : a ≤ x) (hby : b ≤ y) (hx : x < π) : heat t x y ≤ heat t a b := by
  have hn : 0 < 3 := by decide
  apply point_source hn ht _ _ _ _ (mirror_density ht x y) (mirror_density ht a b)
  intro k
  obtain ⟨G,hG,he⟩ := bump_mode hn k
  obtain ⟨U,hu⟩ := extend_test triple_reduction hG 1
  have heq : (fun g : SU 3 => ((1:ℂ)*G g.val).re) = fun g => bump g^k := by
    funext g
    rw [one_mul,he,Complex.ofReal_re]
  rw [heq] at hu
  have ev := hu.evolution gauge_three (by simp)
    (triple_starter.pow (fun _ _ => bump_nonneg _) k)
  simpa only [reflect,hu.future t ht,weighted] using
    ev.rectangle gauge_three ht hl hr hax hby hx

theorem signs (ht : 0 < t) (hi : inside x y) (hy : 0 ≤ y) :
    dx heat t x y ≤ 0 ∧ dy heat t x y ≤ 0 := by
  have h := hi.1
  rw [abs_of_nonneg hy] at h
  constructor
  · have ha : AntitoneOn (fun z => heat t z y) (Set.Ioo (3*y) π) :=
      fun _ hr _ hs he => rectangle ht ⟨hy,hr.1.le,hr.2.le,by simp⟩
        ⟨hy,hs.1.le,hs.2.le,by simp⟩ he le_rfl hs.2
    rw [dx,← derivWithin_of_mem_nhds (Ioo_mem_nhds h hi.2)]
    exact ha.derivWithin_nonpos
  rcases hy.eq_or_lt with rfl|hy
  · exact (dy_zero ht x).le
  have ha : AntitoneOn (heat t x) (Set.Ioo 0 (x/3)) :=
    fun _ hr _ hs he => rectangle ht ⟨hr.1.le,by linarith [hr.2],hi.2.le,by simp⟩
      ⟨hs.1.le,by linarith [hs.2],hi.2.le,by simp⟩ le_rfl he hi.2
  rw [dy,← derivWithin_of_mem_nhds (Ioo_mem_nhds hy (show y < x/3 by linarith))]
  exact ha.derivWithin_nonpos
end
end HeatKernel.FirstFoot.Triangle
