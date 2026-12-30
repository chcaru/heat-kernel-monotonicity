/-
Construct the hexagonal axes from the two simple roots of A2 or G2.
-/
import PolarHeat.HexFrameEntry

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

variable {A C : V} {k : ℤ}

theorem hex_pair (f : Frame R q) (ha : a ∈ base R q)
    (full : ∀ x, x ∈ base R q ↔ x = a ∨ x = b) (hk : k = 3 ∨ k = 1)
    (he : 2 * ⟪a,b⟫ = -‖a‖^2) (hd : 12*‖b‖^2 = ((k:ℝ)^2+3)*‖a‖^2) :
    Nonempty (Cartan R) := by
  let ρ := ‖a‖^2/12
  let A := (1/2:ℝ) • a
  let C := (k:ℝ)⁻¹ • (b+A)
  have hp : 0 < ρ := div_pos (pow_pos (norm_pos_iff.mpr (f.ne ha.1.1)) _) (by norm_num)
  have hu : ‖A‖^2 = 3*ρ := by
    unfold A ρ
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num)];ring
  have hh : ⟪A,b⟫ = -(3*ρ) := by
    unfold A ρ
    rw [real_inner_smul_left]
    linarith
  have hn : (0:ℝ) < k := by rcases hk with rfl|rfl <;> norm_num
  apply Hex.cartan (ρ := ρ) (A := A) (C := C) _ f hk
  refine ⟨hp,hu,?_,?_,?_⟩
  · unfold C
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (by positivity),norm_add_sq_real,real_inner_comm A b,
      hu,hh]
    unfold ρ
    field_simp
    linarith
  · unfold C
    rw [real_inner_smul_right,inner_add_right,hh,real_inner_self_eq_norm_sq,hu]
    ring
  intro x
  rw [full,show (2:ℝ) • A = a by unfold A;module,show -A + (k:ℝ) • C = b by
    unfold C;rw [smul_inv_smul₀ hn.ne'];abel]

theorem rank_two {v : ℕ → V} (f : Frame R q) (h : Chain R q 1 v) (ht : Exhausts R q 1 v)
    (he : Bond (v 0) (v 1) 1 ∨ Edge (v 0) (v 1) 3) : Nonempty (Cartan R) := by
  have ha := h.vertex 0 (by decide)
  have hb := h.vertex 1 (by decide)
  have hall (x) : x ∈ base R q ↔ x = v 0 ∨ x = v 1 := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := ht _ hx
      interval_cases i <;> simp
    rintro (rfl|rfl) <;> assumption
  have h1 := f.ne ha.1.1
  have h2 := f.ne hb.1.1
  rcases he with u|u|u
  · obtain ⟨e₁,e₂⟩ := u.metric h1 h2
    exact hex_pair f ha hall (k := 3) (Or.inl rfl) e₁ (by push_cast;linarith)
  · obtain ⟨e₁,e₂⟩ := u.metric h1 h2
    exact hex_pair f ha hall (k := 1) (Or.inr rfl) e₁ (by push_cast;linarith)
  obtain ⟨e₁,e₂⟩ := u.metric h2 h1
  exact hex_pair f hb (fun x => (hall x).trans or_comm)
    (k := 1) (Or.inr rfl) e₁ (by push_cast;linarith)

end Grid

end
end PolarHeat.Dynkin
