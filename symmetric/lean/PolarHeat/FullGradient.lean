/-
The common partial determines both radial derivatives with opposite signs.
-/
import PolarHeat.FullFoot

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

namespace Full

def Gradient (f : Fin (n+1) → V) (A : StrongDual ℝ V) (b : ℝ) :=
  A (f 0) = 0 ∧ ∀ i, i ≠ 0 → A (f i) = b

variable {B : StrongDual ℝ V} {b : ℝ}

lemma Gradient.sum (h : Gradient f B b) : B (∑ i,f i) = n*b := by
  rw [map_sum]
  have ht (i) : B (f i) = b - if i = 0 then b else 0 := by
    by_cases he : i = 0
    · simp [he,h.1]
    simp [he,h.2 _ he]
  simp [ht,sum_sub_distrib]
  ring

lemma Gradient.radial (h : Gradient f B b) :
    B (center f) = n*gap n*b ∧ B (center f-halfSum f) = n*(gap n-1/2)*b := by
  simp only [center,halfSum,map_sub,map_add,map_smul,smul_eq_mul,h.1,h.sum]
  constructor <;> ring

lemma Gradient.zero (c : Chart r f) (h : Gradient f B 0) : B = 0 := by
  ext1 y
  have ht (i) : B (f i) = 0 := by
    rcases eq_or_ne i 0 with rfl|e
    · exact h.1
    exact h.2 _ e
  change B y = 0
  have hy : y ∈ space f := by rw [c.spans];trivial
  induction hy using Submodule.span_induction with
  | mem _ hz => obtain ⟨i,rfl⟩ := hz;exact ht i
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | smul _ _ _ hu => rw [map_smul,hu,smul_zero]

lemma Gradient.opposite (h : Gradient f B b) (hn : 2 ≤ n) (hb : b ≠ 0) :
    B (center f) * B (center f-halfSum f) < 0 := by
  have h₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨ha,hh⟩ := gap_range hn
  rw [h.radial.1,h.radial.2]
  have hp := mul_pos (mul_pos (sq_pos_of_pos h₀) ha) (sq_pos_of_ne_zero hb)
  convert! mul_neg_of_pos_of_neg hp (show gap n-1/2 < 0 by linarith) using 1
  ring

end Full

end
end PolarHeat.ClassicalType
