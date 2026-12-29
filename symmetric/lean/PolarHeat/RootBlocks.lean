/-
The components of the restricted roots, the Euclidean part and the period inclusions.
-/
import PolarHeat.Midpoint
import PolarHeat.QuotientTest

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

def linked (R : ι → Factor V) : ι → ι → Prop :=
  Relation.EqvGen (fun i j => ⟪(R i).a,(R j).a⟫ ≠ 0)

def block (R : ι → Factor V) (i : ι) :=
  Submodule.span ℝ {v | ∃ j, linked R i j ∧ (R j).a = v}

def euclidean (R : ι → Factor V) (z : V) : Prop := ∀ i, ⟪(R i).a,z⟫ = 0

def single (R : ι → Factor V) (z : V) : Prop := euclidean R z ∨ ∃ i, z ∈ block R i

def isolated (R : ι → Factor V) (i : ι) : Prop :=
  ∀ j, j ≠ i → ⟪(R i).a,(R j).a⟫ = 0

def axis (R : ι → Factor V) (i : ι) := (‖(R i).a‖ ^ 2)⁻¹ • (R i).a

structure Periods (R : ι → Factor V) (L Q : Submodule ℤ V) : Prop where
  nz : ∀ i, (R i).a ≠ 0
  pos : ∀ i, 0 < (R i).m
  distinct : ∀ i j, (R i).a = (R j).a ∨ (R i).a = -(R j).a → i = j
  integral : ∀ z ∈ L, ∀ i, ∃ n : ℤ, ⟪(R i).a,z⟫ = n
  sub : Q ≤ L
  coroot : ∀ i, (2 : ℝ) • axis R i ∈ Q
  cover : Q ≤ Submodule.span ℤ {z | z ∈ L ∧ single R z}

omit [Fintype ι] in
lemma orthogonal (h : ¬linked R i j) : ⟪(R i).a,(R j).a⟫ = 0 :=
  by_contra fun e => h (Relation.EqvGen.rel _ _ e)

omit [Fintype ι] in
lemma linked.join (h : linked R i j) (g : linked R j k) : linked R i k :=
  Relation.EqvGen.trans _ _ _ h g

omit [Fintype ι] in
lemma linked.rev (h : linked R i j) : linked R j i := Relation.EqvGen.symm _ _ h

omit [Fintype ι] in
lemma linked.mem (h : linked R i j) : (R j).a ∈ block R i :=
  Submodule.subset_span ⟨_,h,rfl⟩

omit [Fintype ι] in
lemma block_orthogonal (h : ¬linked R i j) (hx : x ∈ block R i) (hy : y ∈ block R j) :
    ⟪x,y⟫ = 0 := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a,ha,rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨b,hb,rfl⟩ := hb
      exact orthogonal (fun e => h ((ha.join e).join hb.rev))
    | zero => exact inner_zero_right _
    | add _ _ _ _ he hf => rw [inner_add_right,he,hf,add_zero]
    | smul _ _ _ he => rw [real_inner_smul_right,he,mul_zero]
  | zero => exact inner_zero_left _
  | add _ _ _ _ he hf => rw [inner_add_left,he,hf,add_zero]
  | smul _ _ _ he => rw [real_inner_smul_left,he,mul_zero]
end
end PolarHeat.Deck
