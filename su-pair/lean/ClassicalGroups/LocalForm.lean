/-
The Cayley transform straightens the group and the involution locus simultaneously.
-/
import ClassicalGroups.CayleyUnitary

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

theorem Domain.straighten (hp : P * P = 1) (hx : Domain X) (hl : X ∈ T.lie) :
    rep P * cay X * (rep P * cay X) = 1 ↔ Off P X := by
  obtain ⟨Q,hq⟩ := hx.group_mem hl
  have h : rep P * cay X * (rep P * cay X) = 1 ↔ cay X * rep P = rep P * star (cay X) := by
    have hu : star (cay X) * cay X = 1 := hq ▸ rep_left Q
    have hv : cay X * star (cay X) = 1 := hq ▸ rep_right Q
    constructor
    · intro he
      have hh := congrArg (fun A => rep P * A * star (cay X)) he
      simp only [← mul_assoc,rep_square hp,one_mul] at hh
      rwa [mul_assoc,hv,mul_one] at hh
    · intro he
      rw [mul_assoc,← mul_assoc (cay X),he,mul_assoc,hu,mul_one,rep_square hp]
  rw [h,← hx.cay_star]
  have hc : cay X * rep P = rep P * cay (star X) ↔ X * rep P = rep P * star X := by
    refine ⟨fun e => ?_,fun e => hx.comm hx.starred e⟩
    simpa only [hx.inv,hx.starred.inv] using hx.image.comm hx.starred.image e
  rw [hc,Anti.skew hl,mul_neg,Off]
  constructor
  · intro he
    rw [mul_assoc,he,mul_neg,← mul_assoc,rep_square hp,one_mul]
  intro he
  have hh := congrArg (fun A => rep P * A) he
  simpa only [← mul_assoc,rep_square hp,one_mul,mul_neg] using hh

def offSpace (P : group T) : Submodule ℝ (Op E) where
  carrier := {X | X ∈ T.lie ∧ Off P X}
  add_mem' := by
    rintro X Y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨T.lie.add_mem hx hy,by rw [Off,mul_add,add_mul,show _ = -X from ex,
      show _ = -Y from ey,neg_add]⟩
  zero_mem' := ⟨T.lie.zero_mem,by simp [Off]⟩
  smul_mem' := by
    rintro c X ⟨hx,ex⟩
    exact ⟨T.lie.smul_mem c hx,by rw [Off,mul_smul_comm,smul_mul_assoc,
      show _ = -X from ex,smul_neg]⟩

theorem off_closed (P : group T) : IsClosed (offSpace P : Set (Op E)) :=
  (T.lie.closed_of_finiteDimensional).inter
    (isClosed_eq (by fun_prop : Continuous fun X => rep P * X * rep P)
      (by fun_prop : Continuous fun X : Op E => -X))
end Polar
end
end HeatKernel.ClassicalGroups
