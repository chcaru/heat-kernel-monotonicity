/-
Conjugate in a coordinate reflection or a coordinate exchange.
-/
import PolarHeat.DirectionsInGroup
import PolarHeat.FourWalls

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Harmonic
variable {ι : Type} [Fintype ι] {R : ι → Factor V} {n : ι → ℕ}
    {m : ℕ} {b : Fin (m+1) → V} {F : Set (Mirror V)} {T U : V ≃ₗᵢ[ℝ] V}

variable {D : Subgroup (V ≃ₗᵢ[ℝ] V)} {w : Mirror V} {A B C Z : V}

lemma Has.apply (ha : Has D A) (hb : Has D B) (he : reflect B A = C) : Has D C := by
  rw [← he]
  exact ha.conjugate hb

lemma fixes (ho : ⟪A,B⟫ = 0) : reflect A B = B :=
  mirror_fixes (w := Mirror.mk A 0) ho

lemma flips (A : V) : reflect A A = -A :=
  mirror_neg (w := Mirror.mk A 0) one_ne_zero (one_smul ℝ _).symm

lemma exchanges (he : ‖A‖^2 = ‖B‖^2) : reflect (A-B) A = B :=
  mirror_swap (w := Mirror.mk (A-B) 0) one_ne_zero (one_smul ℝ _).symm he

lemma Has.plus (ha : Has D (A-B)) (hb : Has D B) (ho : ⟪A,B⟫ = 0) : Has D (A+B) := by
  apply ha.apply hb
  rw [map_sub,fixes (by rwa [real_inner_comm]),flips,sub_neg_eq_add]

lemma Has.reversed (ha : Has D (A-B)) : Has D (B-A) := by
  rw [← has_neg,neg_sub]
  exact ha

lemma Has.next (ha : Has D (A-B)) (hb : Has D (B-C)) (he : ‖B‖^2 = ‖C‖^2)
    (hab : ⟪A,B⟫ = 0) (hac : ⟪A,C⟫ = 0) : Has D (A-C) := by
  apply ha.apply hb
  rw [map_sub,fixes (by rw [real_inner_comm,inner_sub_right,hab,hac,sub_zero]),exchanges he]
end
end PolarHeat.Enlarged
