/-
Translation in commuting summands before taking a possible central quotient.
-/
import PolarHeat.SummandPythagoras

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Submodule

variable {M} {D : Submodule ℝ T} (s : M.Summand D) [FiniteDimensional ℝ T]
include s

variable {X : Type} [MetricSpace X] (q : M.Orbit X)
include q

theorem Summand.distance_move {a b x y : T}
    (hv : v ∈ D) (hw : w ∈ Dᗮ) (ha : a ∈ D) (hb : b ∈ Dᗮ)
    (hx : x ∈ D) (hy : y ∈ Dᗮ)
    (he : M.point x = M.travel (-v) (M.point a))
    (hf : M.point y = M.travel (-w) (M.point b)) :
    dist (q.exp (v+w)) (q.exp (a+b)) = dist q.o (q.exp (x+y)) := by
  have h₁ (t : T) : q.move (M.travel (-t)) (q.exp t) = q.exp 0 := by
    rw [← q.translated (by rw [map_neg];exact (Commute.refl _).neg_left :
      Commute (M.P (-t)) (M.P t)),neg_add_cancel]
  have h₂ : q.move (M.travel (-v)) (q.exp a) = q.exp x := q.inj (by
    rw [q.action (M.travel_mem _),q.image,q.image,he])
  have h₃ : q.move (M.travel (-w)) (q.exp b) = q.exp y := q.inj (by
    rw [q.action (M.travel_mem _),q.image,q.image,hf])
  have hx' : x ∈ Dᗮᗮ := by rwa [orthogonal_orthogonal]
  rw [← (q.move (M.travel (-v))).dist_eq (q.exp (v+w)) _,
    s.apply_left q hv D.zero_mem (D.neg_mem hv) hw (h₁ v),zero_add,
    s.apply_left q ha hx (D.neg_mem hv) hb h₂,add_comm x b,
    ← (q.move (M.travel (-w))).dist_eq (q.exp w) _,h₁,q.zero,
    s.complement.apply_left q hb hy (Dᗮ.neg_mem hw) hx' h₃,add_comm y x]

end SymmetricPair
end
end PolarHeat
