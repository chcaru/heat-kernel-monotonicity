/-
Orthogonal projection to a Lie algebra block, with the trace metric.
-/
import ClassicalGroups.Levels

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

structure Projection (T : Anti E) (A : Op E) : Prop where
  star_eq : star A = A
  fixed : T.twist A = A
  square : A * A = A

theorem positive_space (hp : P * P = 1) : Projection T (B P) :=
  ⟨B_star _,B_fixed _,project_idem hp⟩

theorem traceForm_nn (X : Op E) : 0 ≤ traceForm X X := div_nonneg (tr_energy_nn X) (by norm_num)

theorem traceForm_zero (X : Op E) (h : traceForm X X = 0) : X = 0 :=
  tr_energy_eq_zero X (by unfold traceForm at h; linarith)

theorem traceForm_pos (hx : X ≠ 0) : 0 < traceForm X X :=
  (traceForm_nn _).lt_of_ne fun e => hx (traceForm_zero X e.symm)

namespace Projection

variable {A : Op E} (h : Projection T A)

include h

theorem dual : T.dual A = A := by rw [Anti.dual_def,h.star_eq,h.fixed]

theorem other : Projection T (1-A) := by
  refine ⟨by simp [h.star_eq],by simp [h.fixed],?_⟩
  rw [sub_mul,mul_sub A,one_mul,mul_one,h.square,sub_self,sub_zero]

theorem on_lie (hx : X ∈ T.lie) : A * X * A ∈ T.lie := by
  constructor
  · rw [star_mul,star_mul,h.star_eq,Anti.skew hx,neg_mul,mul_neg,← mul_assoc]
  · rw [T.twist_mul,T.twist_mul,h.fixed,Anti.fixed hx]

def proj : (↥T.lie) →ₗ[ℝ] (↥T.lie) where
  toFun X := ⟨A * X.val * A,h.on_lie X.property⟩
  map_add' X Y := Subtype.ext (by simp [mul_add,add_mul])
  map_smul' c X := Subtype.ext (by simp)

def space := LinearMap.range h.proj

theorem idem (X : Op E) : A * (A * X * A) * A = A * X * A := by
  rw [← mul_assoc,← mul_assoc,h.square,mul_assoc (A * X),h.square]

theorem is_proj : LinearMap.IsProj h.space h.proj := by
  refine ⟨fun x => LinearMap.mem_range_self _ x,?_⟩
  rintro _ ⟨x,rfl⟩
  exact Subtype.ext (h.idem _)

theorem space_iff (x : T.lie) : x ∈ h.space ↔ A * x.val * A = x.val := by
  constructor
  · rintro ⟨y,rfl⟩
    exact h.idem _
  intro he
  exact ⟨x,Subtype.ext he⟩

theorem mixed_zero (X Y : Op E) : traceForm (A * X * A) ((1-A) * Y * (1-A)) = 0 := by
  have h0 : A * (1-A) = 0 := by rw [mul_sub,mul_one,h.square,sub_self]
  simp only [traceForm,star_mul,h.star_eq,← mul_assoc,mul_assoc (A * star X) A,h0]
  simp

theorem energy (X : Op E) : traceForm (A * X * A) X = traceForm (A * X * A) (A * X * A) := by
  rw [traceForm,traceForm,star_mul,star_mul,h.star_eq]
  have he : A * (star X * A) * (A * X * A) = A * (star X * A) * X * A := by
    rw [← mul_assoc,← mul_assoc,mul_assoc A _ A,mul_assoc (star X),h.square]
  rw [he,tr_cycle _ X A,← mul_assoc A A,h.square]

end Projection
end Polar
end
end HeatKernel.ClassicalGroups
