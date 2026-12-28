/-
Reading off the center and its lower neighbor.
-/
import ClassicalGroups.SequentialProfile

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip
variable {F : Strip} {j k d : ℕ}

structure Barrier where
  d : ℕ
  cells : List Node
  x : RatPoint
  y : RatPoint
  mid : Site
  prev : Site

namespace Barrier

def ok (P : Barrier) (F : Strip) :=
  decide (1 ≤ P.d) && decide (P.d+2 ≤ F.L) &&
  F.check P.d 0 0 P.cells &&
  P.x.le (height P.cells P.d) && P.y.le (height P.cells (P.d-1)) &&
  (0:RatPoint).le P.x && (0:RatPoint).le P.y &&
  F.sharpTest P.mid P.d P.d && F.sharpTest P.prev (P.d-1) P.d

structure Data (P : Barrier) (n : ℕ) (t : ℝ) : Prop where
  mid : Sharp n t P.mid.A.value P.mid.a.value P.mid.q.value P.mid.D.value P.mid.U.value
  prev : Sharp (n-1) t P.prev.A.value P.prev.a.value P.prev.q.value P.prev.D.value P.prev.U.value
  x : P.x.value ≤ gap n t
  y : P.y.value ≤ gap (n-1) t
  xp : 0 ≤ P.x.value
  yp : 0 ≤ P.y.value

theorem data {P : Barrier} (h : Holds F n t) (hc : P.ok F = true) : P.Data n t := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,le_true,lit0] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl,hu⟩,hb⟩,hx⟩,hy⟩,hp⟩,hq⟩,h1⟩,h2⟩ := hc
  have := h.left
  have he := major h (j:=n-P.d) (by omega) (by omega) hb zero_lt_one le_rfl
    (by rw [lit0,mul_zero];exact (gap_range (by omega) h.pos).1.le)
  simp only [one_mul] at he
  refine ⟨sharp_ok h (by omega) rfl h1,sharp_ok h (by omega) (by omega) h2,?_,?_,hp,hq⟩
  · exact hx.trans (by simpa [show n-P.d+P.d=n by omega] using he P.d)
  exact hy.trans (by simpa [show n-P.d+(P.d-1)=n-1 by omega] using he (P.d-1))

end Barrier

end Strip
end
end HeatKernel.FirstFoot.Ensemble
