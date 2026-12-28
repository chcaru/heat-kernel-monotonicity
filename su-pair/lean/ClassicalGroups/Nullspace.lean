/-
The Hessian radical consists exactly of off-diagonal skew directions.
-/
import ClassicalGroups.NormalForm

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

variable {f : group T → ℝ}

def Radical (f : group T → ℝ) (P : group T) (X : Op E) : Prop :=
  ∃ hx : X ∈ T.lie, ∀ Y : Op E, ∀ hy : Y ∈ T.lie, along hx (along hy f) P = 0

def Off (P : group T) (X : Op E) : Prop := rep P * X * rep P = -X

theorem off_iff (hp : P * P = 1) (X : Op E) :
    Off P X ↔ B P * X * B P = 0 ∧ (1-B P) * X * (1-B P) = 0 := by
  have he : rep P * X * rep P + X =
      (2:ℂ) • (B P * X * B P + (1-B P) * X * (1-B P)) := by
    rw [project_formula hp,two_smul]
    simp only [sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add]
    module
  rw [Off,← add_eq_zero_iff_eq_neg,he,smul_eq_zero]
  simp only [OfNat.ofNat_ne_zero,false_or]
  constructor
  · intro h
    have hz := congrArg (fun A => B P * A * B P) h
    have hn : B P * (1-B P) = 0 := by rw [mul_sub,mul_one,project_idem hp,sub_self]
    rw [mul_add,add_mul,(positive_space hp).idem,← mul_assoc,← mul_assoc,hn] at hz
    simp only [zero_mul,add_zero,mul_zero] at hz
    exact ⟨hz,by rwa [hz,zero_add] at h⟩
  · rintro ⟨h1,h2⟩
    rw [h1,h2,add_zero]

theorem Normal.radical (hf : Normal f P) (hp : P * P = 1) :
    Radical f P X ↔ X ∈ T.lie ∧ Off P X := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  have hA := positive_space hp
  rw [off_iff hp]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_,?_⟩
    · have hh := h _ (hA.on_lie hx)
      rw [he,traceForm_symm (B P * X * B P),hA.mixed_zero,mul_zero,zero_sub,neg_eq_zero,
        mul_eq_zero] at hh
      exact traceForm_zero _ (hh.resolve_left ha.ne')
    · have hh := h _ (hA.other.on_lie hx)
      rw [he,hA.mixed_zero,mul_zero,sub_zero,mul_eq_zero] at hh
      exact traceForm_zero _ (hh.resolve_left hb.ne')
  rintro ⟨hx,h1,h2⟩
  refine ⟨hx,fun Y hy => ?_⟩
  rw [he,h1,h2]
  simp [traceForm]
end Polar
end
end HeatKernel.ClassicalGroups
