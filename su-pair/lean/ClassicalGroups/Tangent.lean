/-
The Lie subspace is exactly the velocity space of matrix curves.
Trace metric, path length and sum of squares use the same scaling.
-/
import ClassicalGroups.Topology

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {X : Op E} {γ : ℝ → group T} {P : group T}

def Velocity (γ : ℝ → group T) (P : group T) (X : Op E) :=
  γ 0 = P ∧ HasDerivAt (rep ∘ γ) (rep P * X) 0

theorem ray_velocity (P : group T) (h : X ∈ T.lie) :
    Velocity (fun s => P * ray h s) P X := by
  refine ⟨by simp,?_⟩
  simpa only [ray_zero,mul_one] using! ray_deriv h P 0

theorem Velocity.tangent (h : Velocity γ P X) : X ∈ T.lie := by
  let α := fun s => P⁻¹ * γ s
  have ha : α 0 = 1 := by simp [α,h.1]
  have hd : HasDerivAt (fun s => rep (α s)) X 0 := by
    have hh := h.2.const_mul (rep P⁻¹)
    rw [← mul_assoc,← rep_mul,inv_mul_cancel,rep_one,one_mul] at hh
    exact hh
  constructor
  · have hv := hd.star.fun_mul hd
    simp only [rep_left,ha,rep_one,mul_one,star_one,one_mul] at hv
    exact eq_neg_of_add_eq_zero_left (hv.unique (hasDerivAt_const ..))
  · let f : Op E →L[ℝ] Op E := ⟨⟨⟨T.twist,T.twist_add⟩,T.twist_real⟩,twist_cont T⟩
    have hh : HasDerivAt (fun s => T.twist (rep (α s))) (T.twist X) 0 :=
      f.hasFDerivAt.comp_hasDerivAt 0 hd
    simp only [rep_fixed] at hh
    exact hh.unique hd

theorem lie_iff (T : Anti E) (P : group T) (X : Op E) :
    X ∈ T.lie ↔ ∃ γ, Velocity γ P X :=
  ⟨fun h => ⟨_,ray_velocity P h⟩,fun ⟨_,h⟩ => h.tangent⟩

theorem any_curve {V : Op E} (hp : γ 0 = P) (hd : HasDerivAt (rep ∘ γ) V 0) :
    Velocity γ P (star (rep P) * V) := by
  refine ⟨hp,?_⟩
  rwa [← mul_assoc,rep_right,one_mul]

theorem left_metric (P : group T) (X Y : Op E) :
    traceForm (rep P * X) (rep P * Y) = traceForm X Y := by
  rw [traceForm,star_mul,mul_assoc,← mul_assoc (star (rep P)),rep_left,one_mul]
  rfl

theorem right_metric (P : group T) (X Y : Op E) :
    traceForm (X * rep P) (Y * rep P) = traceForm X Y := by
  rw [traceForm,star_mul,← mul_assoc,tr_cycle,← mul_assoc,rep_right,one_mul]
  rfl

theorem trace_norm {Y : Op E} (h : X ∈ T.lie) (hy : Y ∈ T.lie) :
    (traceForm X Y : ℂ) = -tr (X * Y) / 2 := by
  have he := Anti.tr_real (A := X * Y) (T := T) (by simp [Anti.fixed h,Anti.fixed hy])
  rw [traceForm_skew h,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.conj_eq_iff_re.mp he,Complex.ofReal_ofNat]
end Polar
end
end HeatKernel.ClassicalGroups
