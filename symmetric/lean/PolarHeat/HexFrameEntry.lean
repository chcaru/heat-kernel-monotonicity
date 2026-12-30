/-
Convert a geometric hexagonal base to the rank-two entry with its normalized axes.
-/
import PolarHeat.HexCoordinatesSum
import PolarHeat.IrreducibleTable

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

structure Hex (R : ι → Factor V) (q : V) (ρ : ℝ) (A C : V) (k : ℤ) : Prop where
  pos : 0 < ρ
  first : ‖A‖^2 = 3*ρ
  second : ‖C‖^2 = ρ
  ortho : ⟪A,C⟫ = 0
  entries : ∀ x, x ∈ base R q ↔ x = (2:ℝ) • A ∨ x = -A + (k:ℝ) • C

namespace Hex
variable (h : Hex R q ρ A C k) (f : Frame R q)
include h f

theorem model : Model R q ρ ![3,1] ![A,C] [![2,0],![-1,k]] := by
  have hp := h.pos
  refine ⟨⟨hp,?_,?_,?_⟩,f,?_⟩
  · intro i
    fin_cases i <;> simp [h.first,h.second,mul_comm]
  · intro i j hn
    fin_cases i <;> fin_cases j <;> simp_all [h.ortho,real_inner_comm A C]
  · intro i
    apply norm_ne_zero_iff.mp
    fin_cases i
    · change ‖A‖ ≠ 0
      intro e; nlinarith [h.first]
    change ‖C‖ ≠ 0
    intro e; nlinarith [h.second]
  intro x
  simp [h.entries,two]

theorem cartan (he : k = 3 ∨ k = 1) : Nonempty (Cartan R) := by
  have hr : ∃ s l : ℝ, 0 ≤ s ∧ 0 < l ∧ ∀ g : V → ℝ, Function.Even g →
      mass R g = s * shortHex A C g + l * longHex A C g := by
    rcases he with rfl|rfl
    · exact A2.weights (h.model f)
    exact G2.weights (h.model f)
  obtain ⟨s,l,hs,hl,hg⟩ := hr
  let r := (3*ρ)⁻¹
  have hp := h.pos
  have hpos : 0 < r := by unfold r;positivity
  have heq : 3*r*ρ = 1 := by unfold r;field_simp
  let u := r • A
  let v := (3*r) • C
  have hu : rescale r u = A := inv_smul_smul₀ hpos.ne' _
  have hv : rescale (3*r) v = C := inv_smul_smul₀ (by positivity) _
  refine ⟨.triangular (r := r) (u := u) (v := v) (s := s) (l := l)
    ⟨⟨hpos,?_,?_,?_⟩,?_,hs,hl,?_⟩⟩
  · unfold u
    rw [norm_smul,mul_pow,Real.norm_of_nonneg hpos.le,h.first]
    unfold r; field_simp
  · unfold v
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (by positivity),h.second]
    linear_combination 3*r * heq
  · unfold u v
    rw [real_inner_smul_left,real_inner_smul_right,h.ortho,mul_zero,mul_zero]
  · apply top_unique
    rw [← f.span,Submodule.span_le]
    have hA : A ∈ space ![u,v] := by
      rw [← hu]; exact (space _).smul_mem _ (space_mem ![u,v] 0)
    have hC : C ∈ space ![u,v] := by
      rw [← hv]; exact (space _).smul_mem _ (space_mem ![u,v] 1)
    intro x hx
    rcases (h.entries _).mp hx with rfl|rfl
    · exact (space _).smul_mem _ hA
    exact (space _).add_mem ((space _).neg_mem hA) ((space _).smul_mem _ hC)
  rwa [hu,hv]
end Hex

end Grid

end
end PolarHeat.Dynkin
