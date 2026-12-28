/-
Finite winding odds as shifted ordinary polynomial coefficients.
-/
import ClassicalGroups.PairedMass

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Middle.Travel
noncomputable section

open ThetaRows Winding RayCount

variable {n : ℕ} {T t : ℝ} (a : Travel n)


theorem even (t : ℝ) (i : ℕ) : a.odds t (2*i) = a.price t i := by simp [odds]

theorem odd (t : ℝ) (i : ℕ) : a.odds t (2*i+1) = (a.price t i)⁻¹ := by
  unfold odds
  rw [if_neg (by omega),show (2*i+1)/2=i by omega]

theorem step (t : ℝ) (m : ℕ) (j : ℤ) :
    P (a.odds t) (2*(m+1)) (j+(m+1:ℕ)) =
      ((1+a.price t m^2) * P (a.odds t) (2*m) (j+m) +
        a.price t m * (P (a.odds t) (2*m) (j-1+m) + P (a.odds t) (2*m) (j+1+m))) /
        a.price t m := by
  have h := a.price_pos t m
  simp only [show 2*(m+1)=2*m+1+1 by omega,P,odd,even,Nat.cast_succ,
    show j+((m:ℤ)+1) = j+1+m by ring]
  field_simp;ring_nf

theorem factor (ht : 0 < T) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℤ, P (a.odds T) (2*m) (j+m) = c * a.freq ht m j := by
  induction m with
  | zero =>
    exact ⟨1,one_pos,fun j => by simp [P,freq,RayCount.trunc,IntegerLaw.partialLaw,IntegerLaw.point]⟩
  | succ m ih =>
    obtain ⟨c,hc,he⟩ := ih
    have hp := a.price_pos T m
    refine ⟨c*(1+a.price T m)^2 / a.price T m,by positivity,fun j => ?_⟩
    rw [a.step,a.pair_mass,he,he,he]
    field_simp

theorem odds_pos (t : ℝ) (i : ℕ) : 0 < a.odds t i := by
  have := a.price_pos t (i/2)
  unfold odds;split <;> positivity

theorem lower (ht : 0 < T) {m : ℕ} (hm : 0 < m) :
    a.price T 0 * P (a.odds T) (2*m) m ≤ 2 * P (a.odds T) (2*m) (m+1) := by
  have h : a.odds T 0 ≤ 1 := by
    change a.price T 0 ≤ 1
    exact ((a.row ht).alpha_range 0).2.le
  refine lower_from_symmetry (fun i => (a.odds_pos _ i).le) h (by omega) _ ?_
  obtain ⟨c,_,he⟩ := a.factor ht m
  rw [show (m:ℤ)-1 = -1+m by ring,add_comm (m:ℤ),he,he,a.symmetric]
end
end HeatKernel.FirstFoot.Middle.Travel
