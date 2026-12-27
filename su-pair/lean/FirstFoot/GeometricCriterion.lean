/-
A negative statement of monotonicity. Even if only proper
interior radii of length-minimizing exponentials are compared,
any strict rise contradicts nonincrease.
-/
import FirstFoot.GeometricIntrinsic
import FirstFoot.GeometricSpeed
import FirstFoot.GeometricCanonical

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def Nonincreasing (H : SU n → ℝ) : Prop :=
  ∀ (X : Mat n) (h : PathInGroup X), star X = -X → X.trace = 0 → 0 < cost X →
    Minimizing X → AntitoneOn (fun r => H (ray X h r)) (Set.Ioo (0:ℝ) 1)

theorem not_nonincreasing {H : SU n → ℝ} (h : Rises H) : ¬ Nonincreasing H := by
  obtain ⟨X,hX,hs,ht,_,_,_,_,hp,hm,b,hb,_,hi⟩ := h
  intro hc
  obtain ⟨r,hr,hr'⟩ := exists_between hb.2
  obtain ⟨s,hq,hq'⟩ := exists_between hr'
  have ha := hi (show r ∈ Set.Ioo b 1 from ⟨hr,hr'⟩) ⟨hr.trans hq,hq'⟩ hq
  exact ha.not_ge (hc X hX hs ht hp hm ⟨hb.1.trans hr,hr'⟩
    ⟨(hb.1.trans hr).trans hq,hq'⟩ hq.le)

end
end HeatKernel.FirstFoot.Geometric
