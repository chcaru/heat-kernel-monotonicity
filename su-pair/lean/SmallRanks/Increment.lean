/-
Unit-speed segments and their matrix increments in one basis.
A linear diagonal model on a short interval is determined by its
values at the two endpoints.
-/
import SmallRanks.Midpoint

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians MetricHeat
variable {n d : ℕ} {u : Vec n} {B : Fin d → Mat n}
    {h : Axes B} {R s r : ℝ} {γ : ℝ → SU n} {U : unitary (Mat n)}

structure Straight (h : Axes B) (γ : ℝ → SU n) (R : ℝ) : Prop where
  cont : Continuous γ
  dist : ∀ r s, 0 ≤ r → r ≤ s → s ≤ R → h.space.dist (γ r) (γ s) = s-r

def portion (γ : ℝ → SU n) (U : unitary (Mat n)) (s : ℝ) := view U ((γ 0)⁻¹ * γ s)

theorem portion_zero (γ : ℝ → SU n) (U : unitary (Mat n)) : portion γ U 0 = 1 := by
  rw [portion,inv_mul_cancel,view_one]

theorem portion_sub (γ : ℝ → SU n) (U : unitary (Mat n)) (s r : ℝ) :
    portion γ U s = portion γ U r * view U ((γ r)⁻¹ * γ s) := by
  rw [portion,portion,← view_mul,mul_assoc,mul_inv_cancel_left]

theorem increment (hr : portion γ U r = point (r • u)) (hs : portion γ U s = point (s • u)) :
    view U ((γ r)⁻¹ * γ s) = point ((s-r) • u) := by
  have he := portion_sub γ U s r
  rw [hs] at he
  have hp : portion γ U r * point ((s-r) • u) = point (s • u) := by
    rw [hr,← point_add,← add_smul,add_sub_cancel]
  rw [he] at hp
  let A := ((γ 0)⁻¹ * γ r)
  have hz := congrArg (view U A⁻¹ * ·) hp
  unfold portion at hz
  rw [← mul_assoc,← mul_assoc,← view_mul,show A⁻¹ * ((γ 0)⁻¹ * γ r) = 1 from inv_mul_cancel _,
    view_one,one_mul,one_mul] at hz
  exact hz.symm

theorem Straight.mid (hg : Straight h γ R) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : s ≤ R) (hd : s-r < π) :
    Halfway h (γ r) (γ s) (γ ((r+s)/2)) := by
  have hh := hg.dist r s hr hrs hs
  exact ⟨hh.trans_lt hd,
    by rw [hh,hg.dist _ _ hr (by linarith) (by linarith)];ring,
    by rw [hh,hg.dist _ _ (by linarith) (by linarith) hs];ring⟩

theorem Straight.half (hg : Straight h γ R) (hn : 0 < n) (hu : cost (generator u) = 1)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ R) (hd : s-r < π)
    (h₁ : portion γ U r = point (r • u)) (h₂ : portion γ U s = point (s • u)) :
    portion γ U ((r+s)/2) = point (((r+s)/2) • u) := by
  have hc : h.space.dist (γ r) (γ s) ^2 = cost (generator ((s-r) • u)) := by
    rw [cost_smul,hu,mul_one,hg.dist r s hr hrs hs]
  have he := (hg.mid hr hrs hs hd).diagonal hn U (increment h₁ h₂) hc
  rw [portion_sub _ _ _ r,he,h₁,← point_add,smul_smul,← add_smul,
    show r+1/2*(s-r)=(r+s)/2 by ring]

theorem Straight.extend (hg : Straight h γ R) (hn : 0 < n)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ R) (hd : s-r < π)
    (h₁ : portion γ U r = point (r • u))
    (h₂ : portion γ U ((r+s)/2) = point (((r+s)/2) • u)) :
    portion γ U s = point (s • u) := by
  have he := congrArg (view U) ((hg.mid hr hrs hs hd).reflect hn)
  rw [view_mul U ((γ r)⁻¹ * γ _) _,increment h₁ h₂] at he
  rw [portion_sub _ _ _ r,h₁,he,← point_add,← point_add,← add_smul,← add_smul,
    show r+(((r+s)/2-r)+((r+s)/2-r))=s by ring]

end
end HeatKernel.FirstFoot.SmallRanks
