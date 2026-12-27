/-
An intrinsic length comparison may use curves with finitely many corners.
Record accumulated length by a continuous primitive of the speed. This
also permits zero-speed arcs and needs no global change-of-variable theorem.
-/
import FirstFoot.PhaseSpeed
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Matrix Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Turns
noncomputable section

variable {n : ℕ} {g : ℝ → Mat n} {L R : ℝ}

theorem through_corners {a b : ℝ} {f : ℝ → ℝ} (S : Finset ℝ)
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, s ∉ S → ∃ v, HasDerivAt f v s ∧ 0 ≤ v) :
    f a ≤ f b := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    have hh (s) (hs : s ∈ interior (Icc a b)) :
        DifferentiableAt ℝ f s ∧ 0 ≤ deriv f s := by
      rw [interior_Icc] at hs
      obtain ⟨v,hv,h⟩ := hd s hs (notMem_empty _)
      exact ⟨hv.differentiableAt,hv.deriv.symm ▸ h⟩
    exact (monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
      (fun s hs => (hh s hs).1.differentiableWithinAt)
      (fun s hs => (hh s hs).2)) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | @insert x S _ ih =>
    by_cases hx : x ∈ Ioo a b
    · refine le_trans (ih hx.1.le (hc.mono (Icc_subset_Icc_right hx.2.le)) ?_)
        (ih hx.2.le (hc.mono (Icc_subset_Icc_left hx.1.le)) ?_)
      · intro s hs hn
        exact hd s ⟨hs.1,hs.2.trans hx.2⟩ (by simp [hs.2.ne,hn])
      · intro s hs hn
        exact hd s ⟨hx.1.trans hs.1,hs.2⟩ (by simp [hs.1.ne',hn])
    refine ih hab hc ?_
    intro s hs hn
    have hne : s ≠ x := fun h => hx (h ▸ hs)
    exact hd s hs (by simp [hne,hn])

def ContinuousEntries (g : ℝ → Mat n) : Prop :=
  ∀ i j, ContinuousOn (fun r => g r i j) (Icc 0 1)

def WithinSU (g : ℝ → Mat n) : Prop :=
  ∀ r ∈ Icc (0:ℝ) 1, g r ∈ specialUnitaryGroup (Fin n) ℂ

/-- The squared speed is the sum of the squared moduli of all entries
of the derivative, the Riemannian norm for the negative trace metric. -/
def HasLength (g : ℝ → Mat n) (L : ℝ) : Prop :=
  WithinSU g ∧ ContinuousEntries g ∧
    ∃ (S : Finset ℝ) (ℓ : ℝ → ℝ), ContinuousOn ℓ (Icc 0 1) ∧ ℓ 0 = 0 ∧ ℓ 1 = L ∧
      ∀ r ∈ Ioo (0:ℝ) 1, r ∉ S →
        ∃ V, VelocityAt g V r ∧ HasDerivAt ℓ (√(speedSq V)) r

theorem HasLength.nonneg (h : HasLength g L) : 0 ≤ L := by
  obtain ⟨_,_,S,ℓ,hc,h0,h1,hd⟩ := h
  rw [← h0,← h1]
  refine through_corners S zero_le_one hc ?_
  intro r hr hs
  obtain ⟨V,_,hv⟩ := hd r hr hs
  exact ⟨_,hv,sqrt_nonneg _⟩

/-- Any proposed upper bound R strictly above length supplies a clock q
on which the original speed is at most R q'. -/
theorem HasLength.clock (h : HasLength g L) (hr : L < R) :
    ∃ (S : Finset ℝ) (q : ℝ → ℝ), ContinuousOn q (Icc 0 1) ∧ q 0 = 0 ∧ q 1 = 1 ∧
      ∀ r ∈ Ioo (0:ℝ) 1, r ∉ S →
        ∃ V v, VelocityAt g V r ∧ HasDerivAt q v r ∧ 0 ≤ v ∧ speedSq V ≤ R^2*v^2 := by
  have hp := h.nonneg.trans_lt hr
  obtain ⟨_,_,S,ℓ,hc,h0,h1,hd⟩ := h
  refine ⟨S,fun r => (ℓ r + (R-L)*r)/R,
    (hc.add (continuousOn_const.mul continuousOn_id)).div_const _,
    by simp [h0],by simp [h1,hp.ne'],?_⟩
  intro r hmem hs
  obtain ⟨V,hv,he⟩ := hd r hmem hs
  refine ⟨V,_,hv,(he.add ((hasDerivAt_id' r).const_mul (R-L))).div_const R,?_,?_⟩
  · exact div_nonneg (add_nonneg (sqrt_nonneg _) (mul_nonneg (sub_nonneg.mpr hr.le)
      zero_le_one)) hp.le
  rw [← mul_pow,mul_div_cancel₀ _ hp.ne',mul_one]
  nlinarith [Real.sq_sqrt (speedSq_nonneg V),sqrt_nonneg (speedSq V)]

end
end HeatKernel.FirstFoot.Turns
