/-
Translate the base points independently to extend a radial splitting to arbitrary pairs.
-/
import PolarHeat.SummandProduct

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

theorem Summand.reduce (hv : v ∈ D) (hw : w ∈ D) :
    ∃ a ∈ D, q.move (M.travel (-v)) (q.exp v) = q.o ∧
      q.move (M.travel (-v)) (q.exp w) = q.exp a := by
  obtain ⟨a,ha,he⟩ := s.closed_shift q (D.neg_mem hv) hw
  refine ⟨a,ha,?_,he.symm⟩
  rw [← q.translated (by rw [map_neg];exact (Commute.refl _).neg_left :
    Commute (M.P (-v)) (M.P v)),neg_add_cancel,q.zero]

omit [FiniteDimensional ℝ T] in
theorem Summand.apply_left {a b c : T} (ha : a ∈ D) (hb : b ∈ D)
    (hc : c ∈ D) (hw : w ∈ Dᗮ) (he : q.move (M.travel c) (q.exp a) = q.exp b) :
    q.move (M.travel c) (q.exp (a+w)) = q.exp (b+w) := by
  rw [add_comm a,add_comm b,q.translated (s a ha w hw).symm,
    q.translated (s b hb w hw).symm,← q.mul (M.travel_mem c) (M.travel_mem w),
    (s.commute hc hw).eq,q.mul (M.travel_mem w) (M.travel_mem c),he]

def Radial (q : M.Orbit X) (D : Submodule ℝ T) : Prop :=
  ∀ v ∈ D, ∀ w ∈ Dᗮ, dist q.o (q.exp (v+w))^2 = dist q.o (q.exp v)^2 + dist q.o (q.exp w)^2

theorem Summand.pythagoras (d : Radial q D) {a b : T}
    (hv : v ∈ D) (hw : w ∈ Dᗮ) (ha : a ∈ D) (hb : b ∈ Dᗮ) :
    dist (q.exp (v+w)) (q.exp (a+b))^2 =
      dist (q.exp v) (q.exp a)^2 + dist (q.exp w) (q.exp b)^2 := by
  obtain ⟨x,hx,h₁,h₂⟩ := s.reduce q hv ha
  obtain ⟨y,hy,h₃,h₄⟩ := s.complement.reduce q hw hb
  have hx' : x ∈ Dᗮᗮ := by rwa [orthogonal_orthogonal]
  rw [← (q.move (M.travel (-v))).dist_eq (q.exp v) _,h₁,h₂,
    ← (q.move (M.travel (-w))).dist_eq (q.exp w) _,h₃,h₄,
    ← (q.move (M.travel (-v))).dist_eq (q.exp (v+w)) _,
    s.apply_left q hv D.zero_mem (D.neg_mem hv) hw (h₁.trans q.zero.symm),zero_add,
    s.apply_left q ha hx (D.neg_mem hv) hb h₂,add_comm x b,
    ← (q.move (M.travel (-w))).dist_eq (q.exp w) _,h₃,
    s.complement.apply_left q hb hy (Dᗮ.neg_mem hw) hx' h₄,add_comm y x,d x hx y hy]

end SymmetricPair
end
end PolarHeat
