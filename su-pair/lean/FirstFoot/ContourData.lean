/-
The contour and measure constructed solely from phase information about the derivative.
-/
import FirstFoot.ContourPotential
import FirstFoot.ContourSides

open Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Contour

def lower (X : ℤ → ℝ) := (X (-1)+X 0)/2

/-- Lift of the argument of F and the two families of rays. -/
structure Lift (F : ℂ → ℂ) (a : ℝ → ℝ → ℝ) : Prop where
  polar : ∀ x t, t ∈ Heights → ∃ r : ℝ, 0 < r ∧
    (F (pt x t)).re = r*cos (a x t) ∧ (F (pt x t)).im = r*sin (a x t)
  cont : ∀ x t, t ∈ Heights → ContinuousAt (fun p : ℝ × ℝ => a p.1 p.2) (x,t)
  span : ∀ t ∈ Heights, ∃ x y : ℝ, a x t < 0 ∧ π < a y t
  first : ∀ t ∈ Heights, Directed (fun x => a x t) t
  last : ∀ t ∈ Heights, Directed (fun x => a x t - π) t

theorem Lift.rays {F : ℂ → ℂ} {a : ℝ → ℝ → ℝ} (L : Lift F a) :
    Rays F a ∧ Rays (-F) (turn a) := by
  constructor
  · refine ⟨L.polar,L.cont,?_,L.first⟩
    intro t ht
    obtain ⟨x,y,hx,hy⟩ := L.span t ht
    exact ⟨x,y,hx,pi_pos.trans hy⟩
  refine ⟨?_,fun x t ht => (L.cont x t ht).sub continuousAt_const,?_,L.last⟩
  · intro x t ht
    obtain ⟨r,hr,he,hi⟩ := L.polar x t ht
    exact ⟨r,hr,by simp [turn,he],by simp [turn,hi]⟩
  intro t ht
  obtain ⟨x,y,hx,hy⟩ := L.span t ht
  exact ⟨x,y,sub_neg.mpr (hx.trans pi_pos),sub_pos.mpr hy⟩

/-- Conditions on F, never on the primitive, its graph or the weights. -/
structure PhaseData (X : ℤ → ℝ) (F : ℂ → ℂ) (a : ℝ → ℝ → ℝ) (d b : ℝ) (q : ℝ := lower X) : Prop where
  lift : Lift F a
  bottom : ∀ u : ℝ, (F u).re = 0 → u = d
  top : Anchor F a b
  gap : Inside X b
  left : Cost (fun t => π/2 - a q t + offset t (d-q))
  right : Cost (fun t => a (X 1) t - π/2 + offset t (X 1-d))

variable {n : ℕ} {T c b d q : ℝ} {P X : ℤ → ℝ} {a : ℝ → ℝ → ℝ}
  {A : Laurent.Deformation P}

theorem PhaseData.band (H : PhaseData X (field c A.B) a d b q) :
    Band (potential c A.B) (field c A.B) a := by
  obtain ⟨w,_,hw⟩ := H.top.lower (b-1) (by linarith)
  obtain ⟨v,_,hv⟩ := H.top.upper (b+1) (by linarith)
  exact ⟨gradient A c,fun _ => (boundary A c _ (Or.inr (im _ _))).2,
    H.lift.rays.1,H.lift.rays.2,⟨w,hw⟩,⟨v,hv⟩⟩

theorem PhaseData.graph_at (H : PhaseData X (field c A.B) a d b q) (hl : q < X 0) :
    ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 π) ∧ Inside X (x π) ∧
      (∀ t ∈ Heights, q < x t ∧ x t < X 1) ∧
      (∀ t ∈ Heights, (potential c A.B (pt (x t) t)).im = 0) ∧
      (∀ t ∈ Heights, 0 < (field c A.B (pt (x t) t)).im) := by
  obtain ⟨x,hc,_,hx,hi,hq⟩ := H.band.graph
    (fun _ => (boundary A c _ (Or.inl (im _ _))).2) H.bottom H.top
    ⟨hl.trans H.gap.1,H.gap.2⟩ (H.band.sides H.left H.right)
  refine ⟨x,hc,hx.symm ▸ H.gap,hi,fun t ht => (hq _ ht).real,
    fun t ht => H.band.up ht (hq _ ht).lower (hq _ ht).upper⟩

theorem PhaseData.curve (H : PhaseData X (field c A.B) a d b) (hr : PeriodRow n T X) :
    ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 π) ∧ Inside X (x π) ∧
      (∀ t ∈ Heights, InStrip n T (fun i : ℕ => X i) (x t)) ∧
      (∀ t ∈ Heights, (potential c A.B (pt (x t) t)).im = 0) ∧
      (∀ t ∈ Heights, 0 < (field c A.B (pt (x t) t)).im) := by
  have hl : lower X < X 0 := by
    unfold lower
    linarith only [hr.strict (show -1 < (0:ℤ) by decide)]
  obtain ⟨x,hc,hx,hi,hv,hf⟩ := H.graph_at hl
  refine ⟨x,hc,hx,?_,hv,hf⟩
  intro t ht
  obtain ⟨ha,hb⟩ := hi t ht
  unfold lower at ha
  refine ⟨?_,by simpa using hb.le⟩
  simp only [Nat.cast_zero,Nat.cast_sub (show 1 ≤ n by have := hr.degree; omega),
    Nat.cast_one,hr.end_one]
  linarith

end Contour

end
end HeatKernel.FirstFoot
