/-
Finite tests for reflection closure, orbit ascent and odd pairings.
-/
import PolarHeat.IntegralDiagramGrid

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

def Closed (w : Row n) (D B : List (Row n)) := ∀ β ∈ B, ∀ α ∈ D,
  exactStep w α β ∧ (act w α β ∈ B ∨ -act w α β ∈ B)

def altitude (τ β : Row n) := |(List.ofFn fun i => τ i * β i).sum|

def Rises (w τ γ : Row n) (D B : List (Row n)) := ∀ β ∈ B, β = γ ∨
  ∃ α ∈ D, altitude τ β < altitude τ (act w α β)

def Odd (w : Row n) (D : List (Row n)) := ∀ α ∈ D, ∃ β ∈ D,
  exactStep w α β ∧ (coeff w α β = -1 ∨ coeff w α β = -3)

instance (w α β : Row n) : Decidable (exactStep w α β) := by unfold exactStep;infer_instance
instance (w : Row n) (D B : List (Row n)) : Decidable (Closed w D B) := by
  unfold Closed;infer_instance
instance (w τ γ : Row n) (D B : List (Row n)) : Decidable (Rises w τ γ D B) := by
  unfold Rises;infer_instance
instance (w : Row n) (D : List (Row n)) : Decidable (Odd w D) := by
  unfold Odd;infer_instance

structure Model (R : ι → Factor V) (q : V) (ρ : ℝ) (w : Row n) (u : Fin n → V)
    (D : List (Row n)) : Prop extends Basis ρ w u where
  frame : Frame R q
  labels : ∀ x, x ∈ base R q ↔ ∃ α ∈ D, x = combine u α

theorem altitude_neg (τ β : Row n) : altitude τ (-β) = altitude τ β := by
  simp [altitude,List.sum_ofFn,Finset.sum_neg_distrib]

namespace Model
variable (h : Model R q ρ w u D)
include h

theorem root (ha : α ∈ D) : combine u α ∈ roots R :=
  ((h.labels _).mpr ⟨_,ha,rfl⟩).1.1

theorem reduced (odd : Odd w D) (hx : x ∈ base R q) : (2:ℝ) • x ∉ roots R := by
  obtain ⟨α,ha,rfl⟩ := (h.labels _).mp hx
  obtain ⟨β,hb,he,hc⟩ := odd α ha
  apply h.frame.odd (h.root ha) (h.root hb)
  rw [h.height_is (h.frame.ne (h.root ha)) he]
  exact_mod_cast hc

end Model

end Grid

end
end PolarHeat.Dynkin
