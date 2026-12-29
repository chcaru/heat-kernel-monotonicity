/-
B3 cross terms by the addition formula. This replaces the pole cancellation and growth argument on the complex torus.
-/
import PolarHeat.TripleInterior

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Triple
noncomputable section


variable {x y z C : ℝ} {p : ℝ → ℝ}



def potential (p : ℝ → ℝ) (C x y z : ℝ) :=
  trace (fun a => -p a^2-C) x y z +
    (slope p x y z ^2 + slope p y z x ^2 + slope p z x y ^2)

lemma Law.ident (hp : Law p C) (hi : Interior x y z) :
    potential p C x y z = -17*C - longs (fun a => p a ^2) x y z / 2 := by
  have h₁ := hp.add hi.d hi.h (by rw [sub_add_sub_cancel];exact hi.f)
  rw [sub_add_sub_cancel] at h₁
  have h₂ := hp.add hi.d hi.i (by rw [show x-y+(y+z)=x+z by ring];exact hi.g)
  rw [show x-y+(y+z)=x+z by ring] at h₂
  have h₃ := hp.sub hi.e hi.i (by rw [show x+y-(y+z)=x-z by ring];exact hi.f)
  rw [show x+y-(y+z)=x-z by ring] at h₃
  have h₄ := hp.sub hi.e hi.h (by rw [show x+y-(y-z)=x+z by ring];exact hi.g)
  rw [show x+y-(y-z)=x+z by ring] at h₄
  have hj (a b : ℝ) : p (b-a) = -p (a-b) := by rw [← hp.odd,neg_sub]
  simp only [potential,trace,longs,slope,hj x y,hj x z,hj y z,add_comm y x,
    add_comm z x,add_comm z y]
  linear_combination hp.add hi.a hi.b hi.e + hp.sub hi.a hi.b hi.d +
    hp.add hi.a hi.c hi.g + hp.sub hi.a hi.c hi.f +
    hp.add hi.b hi.c hi.i + hp.sub hi.b hi.c hi.h +
    (h₁+h₂+h₃+h₄)/2
end
end PolarHeat.ClassicalType.Triple
