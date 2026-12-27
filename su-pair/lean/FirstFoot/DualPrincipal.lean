/-
A left null vector would give a finite sequence with too many vanishing moments.
-/
import FirstFoot.DualTwo

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n m r : ℕ} {y : ℝ}

theorem principal_nonzero (m r : ℕ) (hr : rotor y ≠ 1) :
    (principal (sites m y r)).det ≠ 0 := by
  let a := sites m y r
  rw [← Matrix.det_transpose]
  intro he
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let x (i : ℕ) := if hi : i < m+r then v ⟨i,hi⟩ else 0
  have hx (j : Fin (m+r)) : momentAt (m+r) (m+r) x (a.y j) (a.r j) = 0 := by
    rw [momentAt,← Fin.sum_univ_eq_sum_range]
    have hh := congrFun hz j
    rw [Matrix.mulVec_apply,dotProduct] at hh
    refine Eq.trans ?_ hh
    refine sum_congr rfl fun i _ => ?_
    simp only [x,dif_pos i.isLt]
    rfl
  have ha : Vanish (m+r) (m+r) x 0 m := by
    intro k hk
    obtain ⟨j,hy,hk'⟩ := covers_zero m r y k hk
    rw [← hy,← hk']
    exact hx j
  have hb : Vanish (m+r) (m+r) x y r := by
    intro k hk
    obtain ⟨j,hy,hk'⟩ := covers_turn m r y k hk
    simpa only [a,hy,hk'] using hx j
  apply hv
  funext i
  have hi := two_sites hr ha hb i.val i.isLt
  rw [show x i.val = v i by simp [x]] at hi
  exact hi

theorem starts (m r : ℕ) (hn : 0 < m+r) (hy : 0 < y) (hu : y < 1) :
    Start m r y :=
  (early_bank hn (principal_nonzero _ _ (rotor_ne hy hu))).start

theorem seeds (hm : 3 ≤ m) : Seeds m := by
  obtain ⟨hp,hu⟩ := Terminal.foot_range hm
  exact ⟨fun d hd _ => starts d 0 hd hp hu,starts m 1 (by omega) hp hu,
    starts m 2 (by omega) hp hu⟩

end DualHeat

end
end HeatKernel.FirstFoot
