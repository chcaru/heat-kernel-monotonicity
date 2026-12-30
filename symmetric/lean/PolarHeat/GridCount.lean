/-
An exact count up to sign gives the weighted mass sum for a checked grid.
-/
import PolarHeat.GridOrbits
import PolarHeat.AxialRoots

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

def noRepeat (B : List (Row n)) : Prop := B.Pairwise fun x y => x ≠ y ∧ x ≠ -y
instance (B : List (Row n)) : Decidable (noRepeat B) := by unfold noRepeat;infer_instance

def total (u : Fin n → V) (B : List (Row n)) (g : V → ℝ) :=
  (B.map fun β => g (combine u β)).sum

def linear (u : Fin n → V) : List (Row n) → (V → ℝ) →ₗ[ℝ] ℝ
  | [] => 0
  | β :: B => sample (combine u β) + linear u B

theorem zero {g : V → ℝ} (hz : ∀ β ∈ B, g (combine u β) = 0) : linear u B g = 0 := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    change g (combine u a) + linear u B g = 0
    rw [hz _ List.mem_cons_self,ih (fun _ h => hz _ (List.mem_cons_of_mem a h)),add_zero]

theorem one (h : Basis ρ w u) (hn : noRepeat B) (hv : β ∈ B) :
    linear u B (atom (combine u β)) = 1 := by
  induction B with
  | nil => simp at hv
  | cons a B ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hn
    change atom _ _ + linear u B (atom (combine u β)) = 1
    rcases List.mem_cons.mp hv with rfl|hv
    · have hz : ∀ y ∈ B, atom (combine u β) (combine u y) = 0 := by
        intro y hy
        have ne : ¬(combine u β = combine u y ∨ combine u β = -combine u y) := by
          rw [← combine_neg,h.injective.eq_iff,h.injective.eq_iff]
          exact not_or.mpr (ha y hy)
        simp [atom,ne]
      rw [zero hz]; simp [atom]
    have he : atom (combine u β) (combine u a) = 0 := by
      rw [atom_comm]
      have ne : ¬(combine u a = combine u β ∨ combine u a = -combine u β) := by
        rw [← combine_neg,h.injective.eq_iff,h.injective.eq_iff]
        exact not_or.mpr (ha β hv)
      simp [atom,ne]
    rw [he,ih hb hv,zero_add]

theorem factor {m : ℝ} (hc : ∀ α ∈ B, mult R (combine u α) = m) (g : V → ℝ) :
    linear u B (fun x => mult R x * g x) = m * total u B g := by
  induction B with
  | nil => simp [linear,total]
  | cons a B ih =>
    change mult R (combine u a) * g (combine u a) + linear u B _ =
      m * (g (combine u a) + total u B g)
    rw [hc _ List.mem_cons_self,ih (fun _ h => hc _ (List.mem_cons_of_mem a h)),mul_add]

theorem append (u : Fin n → V) (B S : List (Row n)) : linear u (B ++ S) = linear u B + linear u S := by
  induction B with
  | nil => simp [linear]
  | cons a B ih => simp [linear,ih,add_assoc]

end Grid

end
end PolarHeat.Dynkin
