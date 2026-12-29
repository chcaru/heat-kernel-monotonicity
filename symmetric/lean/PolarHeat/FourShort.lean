/-
Expansion of the twelve short roots in the six off-diagonal positions.
-/
import PolarHeat.FourInequalities

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}

set_option maxHeartbeats 800000 in
lemma expand_s12 (x : V)
    (p : Column A B C D u 1 0 0 0) (q : Column A B C D v 0 1 1 1) :
    short A B C D (mixedTest x u v) = s12 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [short,pair,mixedTest,inner_sub_left,inner_add_left,
    p1,p2,p3,p4,q1,q2,q3,q4,s12,symDiff]
  ring

set_option maxHeartbeats 800000 in
lemma expand_s13 (x : V)
    (p : Column A B C D u 1 0 0 0) (q : Column A B C D v 0 1 1 (-2)) :
    short A B C D (mixedTest x u v) = s13 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [short,pair,mixedTest,inner_sub_left,inner_add_left,
    p1,p2,p3,p4,q1,q2,q3,q4,s13,symDiff]
  ring

set_option maxHeartbeats 800000 in
lemma expand_s14 (x : V)
    (p : Column A B C D u 1 0 0 0) (q : Column A B C D v 0 1 (-1) 0) :
    short A B C D (mixedTest x u v) = s14 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [short,pair,mixedTest,inner_sub_left,inner_add_left,
    p1,p2,p3,p4,q1,q2,q3,q4,s14,symDiff]
  ring

set_option maxHeartbeats 800000 in
lemma expand_s23 (x : V)
    (p : Column A B C D u 0 1 1 1) (q : Column A B C D v 0 1 1 (-2)) :
    short A B C D (mixedTest x u v) = s23 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [short,pair,mixedTest,inner_sub_left,inner_add_left,
    p1,p2,p3,p4,q1,q2,q3,q4,s23,rowU,symSum]
  rw [add_comm ⟪C,x⟫ ⟪B,x⟫,add_comm ⟪D,x⟫ ⟪B,x⟫,add_comm ⟪D,x⟫ ⟪C,x⟫]
  ring

set_option maxHeartbeats 800000 in
lemma expand_s24 (x : V)
    (p : Column A B C D u 0 1 1 1) (q : Column A B C D v 0 1 (-1) 0) :
    short A B C D (mixedTest x u v) = s24 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [short,pair,mixedTest,inner_sub_left,inner_add_left,
    p1,p2,p3,p4,q1,q2,q3,q4,s24,rowU,symSum]
  rw [add_comm ⟪C,x⟫ ⟪B,x⟫]
  ring

set_option maxHeartbeats 800000 in
lemma expand_s34 (x : V)
    (p : Column A B C D u 0 1 1 (-2)) (q : Column A B C D v 0 1 (-1) 0) :
    short A B C D (mixedTest x u v) = s34 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [short,pair,mixedTest,inner_sub_left,inner_add_left,
    p1,p2,p3,p4,q1,q2,q3,q4,s34,symSum]
  ring
end
end PolarHeat.PDE.Four
