/-
Integration identities for the incident cone. Translation in d is free. Inward translation along -q increases the density.
-/
import PolarHeat.FaceAverage

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section


open MeasureTheory

variable {X : Type} [TopologicalSpace X]



/-- At integration time u the four heat fields include the factor
Gᵤ. The last three are spatial derivatives of Y before weighting. -/
structure Slice (X : Type) [TopologicalSpace X] where
  mass : C(X,ℝ)
  radial : C(X,ℝ)
  pole : C(X,ℝ)
  tangent : C(X,ℝ)

structure Coordinates (X : Type) [TopologicalSpace X] where
  yy : C(X,ℝ)
  yq : C(X,ℝ)
  qq : ℝ
  yd : C(X,ℝ)
  B : C(X,ℝ)

namespace Coordinates

variable (p : Coordinates X) (s : Slice X) (ε r : ℝ)

def shift : C(X,ℝ) := p.yy + (2*ε) • p.yq + (ε^2*p.qq) • (1:C(X,ℝ))

def weight : C(X,ℝ) := (1/2:ℝ) • (p.yd * p.B)

def linear : C(X,ℝ) := p.yd * s.mass

def adjust : C(X,ℝ) := p.weight * s.mass

def along : C(X,ℝ) := s.tangent + (1/(2*r)) • p.linear s

def radialError : C(X,ℝ) :=
  (s.radial + ε • s.pole) + (1/(2*r)) •
    ((p.yy + (1+ε) • p.yq + (ε * p.qq) • (1:C(X,ℝ))) * s.mass)

def diagonal (t ε : ℝ) : C(X,ℝ) :=
  (1-ε) • p.along s ((1-ε)*t) + p.adjust s

end Coordinates

/-- The translation and scaling relations for the Gaussian average
against a homogeneous weight of effective dimension D. -/
structure Stein (E : Average X) (p : Coordinates X) (s : Slice X) (u D : ℝ) : Prop where
  tangent : E.val s.tangent = 1/(2*u) * E.val (p.linear s)
  dilation : E.val s.radial = 1/(2*u)*E.val (p.yy * s.mass) - D*E.val s.mass
  inward : 1/(2*u)*E.val (p.yq * s.mass) ≤ E.val s.pole

namespace Stein
variable {E : Average X} {p : Coordinates X} {s : Slice X} {D ε t : ℝ}

lemma terminal (h : Stein E p s (ε*t) D) (he : 0 < ε) (he' : ε < 1) (ht : 0 < t) :
    E.val (p.diagonal s t ε) = E.val s.tangent + E.val (p.adjust s) := by
  rw [Coordinates.diagonal,Coordinates.along,map_add,map_smul,map_add,map_smul,h.tangent,
    smul_eq_mul,smul_eq_mul]
  have h0 := sub_pos.mpr he'
  field_simp
  ring

lemma second (h : Stein E p s (ε*t) D) (he : 0 < ε) (he' : ε < 1) (ht : 0 < t) :
    E.val (p.shift ε * s.mass) ≤
    2*ε*((1-ε)*t)*(D*E.val s.mass + E.val (p.radialError s ε ((1-ε)*t))) := by
  simp only [Coordinates.shift,Coordinates.radialError,add_mul,smul_mul_assoc,one_mul,
    map_add,map_smul,smul_eq_mul,h.dilation]
  have hv := mul_le_mul_of_nonneg_left h.inward
    (show 0 ≤ 2*ε*((1-ε)*t)*ε by have := sub_pos.mpr he'; positivity)
  have hn := sub_pos.mpr he'
  field_simp at hv ⊢
  linarith only [mul_le_mul_of_nonneg_left hv (mul_pos he hn).le]

end Stein
end
end PolarHeat.Face
