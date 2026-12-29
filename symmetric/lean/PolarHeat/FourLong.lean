/-
Expansion of the twelve long roots in the six off-diagonal positions.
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
lemma expand_l12 (x : V)
    (p : Column A B C D u 1 0 0 0) (q : Column A B C D v 0 1 1 1) :
    long A B C D (mixedTest x u v) = l12 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [long,pair,mixedTest,inner_sub_left,inner_add_left,real_inner_smul_left,
    p1,p2,p3,p4,q1,q2,q3,q4,l12,symDiff]
  ring

set_option maxHeartbeats 800000 in
lemma expand_l13 (x : V)
    (p : Column A B C D u 1 0 0 0) (q : Column A B C D v 0 1 1 (-2)) :
    long A B C D (mixedTest x u v) = l13 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [long,pair,mixedTest,inner_sub_left,inner_add_left,real_inner_smul_left,
    p1,p2,p3,p4,q1,q2,q3,q4,l13,symDiff]
  ring

set_option maxHeartbeats 800000 in
lemma expand_l14 (x : V)
    (p : Column A B C D u 1 0 0 0) (q : Column A B C D v 0 1 (-1) 0) :
    long A B C D (mixedTest x u v) = l14 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [long,pair,mixedTest,inner_sub_left,inner_add_left,real_inner_smul_left,
    p1,p2,p3,p4,q1,q2,q3,q4,l14,symDiff]
  ring

set_option maxHeartbeats 800000 in
lemma expand_l23 (x : V)
    (p : Column A B C D u 0 1 1 1) (q : Column A B C D v 0 1 1 (-2)) :
    long A B C D (mixedTest x u v) = l23 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [long,pair,mixedTest,inner_sub_left,inner_add_left,real_inner_smul_left,
    p1,p2,p3,p4,q1,q2,q3,q4,l23,rowV,symSum]
  ring

set_option maxHeartbeats 800000 in
lemma expand_l24 (x : V)
    (p : Column A B C D u 0 1 1 1) (q : Column A B C D v 0 1 (-1) 0) :
    long A B C D (mixedTest x u v) = l24 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [long,pair,mixedTest,inner_sub_left,inner_add_left,real_inner_smul_left,
    p1,p2,p3,p4,q1,q2,q3,q4,l24,rowV,symSum]
  ring

set_option maxHeartbeats 800000 in
lemma expand_l34 (x : V)
    (p : Column A B C D u 0 1 1 (-2)) (q : Column A B C D v 0 1 (-1) 0) :
    long A B C D (mixedTest x u v) = l34 ⟪A,x⟫ ⟪B,x⟫ ⟪C,x⟫ ⟪D,x⟫ := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  simp only [long,pair,mixedTest,inner_sub_left,inner_add_left,real_inner_smul_left,
    p1,p2,p3,p4,q1,q2,q3,q4,l34,symSum]
  ring
end
end PolarHeat.PDE.Four
