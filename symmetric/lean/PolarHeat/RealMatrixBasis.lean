/-
The elementary matrices form a basis under the intrinsic dimension identity.
-/
import PolarHeat.RealMatrixDot
import PolarHeat.FrameDimension

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

variable [FiniteDimensional ℝ T]

abbrev Cell (s : ℕ) := (Fin 3 ⊕ Fin s) × Fin 3

theorem frame : Frame (fun p : Cell s => d.entry p.1 p.2) where
  pos p := by
    have h := d.entry_dot p.1 p.1 p.2 p.2
    rw [if_pos ⟨rfl,rfl⟩,real_inner_self_eq_norm_sq] at h
    exact pos_of_mul_pos_right (h.symm ▸ one_pos) d.pos.le
  ortho p q hpq := by
    have h := d.entry_dot p.1 q.1 p.2 q.2
    rw [if_neg (fun e => hpq (Prod.ext e.1 e.2))] at h
    exact (mul_eq_zero.mp h).resolve_left d.pos.ne'

theorem spans (ht : finrank ℝ T = (3+s)*3) :
    space (fun p : Cell s => d.entry p.1 p.2) = ⊤ :=
  d.frame.independent.span_eq_top_of_card_eq_finrank (by simp [Cell,ht])

def basis (d : M.ShortBasis X r s f) (ht : finrank ℝ T = (3+s)*3) :
    Basis (Cell s) ℝ T := Basis.mk d.frame.independent (d.spans ht).ge

lemma basis_apply (ht : finrank ℝ T = (3+s)*3) (p : Cell s) :
    d.basis ht p = d.entry p.1 p.2 := Basis.mk_apply _ _ _

end ShortBasis

end SymmetricPair
end
end PolarHeat
