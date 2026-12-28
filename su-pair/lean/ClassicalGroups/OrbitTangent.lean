/-
The Hessian kernel equals the actual velocity space of the conjugacy class and of the critical locus.
-/
import ClassicalGroups.Nullspace

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

def TangentTo (S : Set (group T)) (P : group T) (X : Op E) : Prop :=
  ∃ γ : ℝ → group T, Velocity γ P X ∧ ∀ᶠ s in 𝓝 0, γ s ∈ S

omit [FiniteDimensional ℂ E] in
theorem conj_square (hp : P * P = 1) {Q : group T} (hc : IsConj P Q) : Q * Q = 1 := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hc
  rw [mul_assoc (g*P),mul_assoc g P g⁻¹,inv_mul_cancel_left,← mul_assoc,
        mul_assoc g P,hp,mul_one,mul_inv_cancel]

theorem orbit_curve (hp : P * P = 1) (hx : X ∈ T.lie) (ho : Off P X) :
    TangentTo {Q | IsConj P Q} P X := by
  let Z := (-1/2:ℝ) • X
  have hz : Z ∈ T.lie := T.lie.smul_mem _ hx
  refine ⟨fun s => ray hz s * P * (ray hz s)⁻¹,⟨by simp,?_⟩,
    Eventually.of_forall (fun s => isConj_iff.mpr ⟨_,rfl⟩)⟩
  have hd : HasDerivAt (fun s => rep (ray hz s)) Z 0 := by
    simpa only [ray_zero,one_mul,rep_one] using ray_deriv hz 1 0
  have he := (hd.mul_const (rep P)).fun_mul hd.star
  simp only [ray_zero,rep_one,one_mul,star_one,mul_one,Anti.skew hz,mul_neg] at he
  simp only [Function.comp_def,rep_mul,rep_inv]
  apply he.congr_deriv
  have hh : X * rep P = -(rep P * X) := by
    have h := congrArg (fun A => rep P * A) ho
    simpa only [← mul_assoc,rep_square hp,one_mul,mul_neg] using h
  unfold Z
  rw [smul_mul_assoc,hh,mul_smul_comm]
  module

theorem squares_tangent (h : TangentTo {Q : group T | Q * Q = 1} P X) (hp : P * P = 1) :
    X ∈ T.lie ∧ Off P X := by
  obtain ⟨γ,hv,hs⟩ := h
  refine ⟨hv.tangent,?_⟩
  have hd := hv.2.fun_mul hv.2
  have he : (fun s => (rep ∘ γ) s * (rep ∘ γ) s) =ᶠ[𝓝 0] (fun _ => (1:Op E)) := by
    filter_upwards [hs] with s h
    simp only [Function.comp_apply,← rep_mul,show γ s * γ s = 1 from h,rep_one]
  have hh := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const ..)
  rw [Function.comp_apply,hv.1,← mul_assoc (rep P) (rep P),rep_square hp,one_mul] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem orbit_tangent (hp : P * P = 1) :
    TangentTo {Q | IsConj P Q} P X ↔ X ∈ T.lie ∧ Off P X := by
  refine ⟨?_,fun ⟨hx,ho⟩ => orbit_curve hp hx ho⟩
  rintro ⟨γ,hv,hs⟩
  exact squares_tangent ⟨γ,hv,hs.mono fun _ h => conj_square hp h⟩ hp

theorem Normal.orbit {f : group T → ℝ} (hf : Normal f P) (hp : P * P = 1) :
    Radical f P X ↔ TangentTo {Q | IsConj P Q} P X :=
  (hf.radical hp).trans (orbit_tangent hp).symm
end Polar
end
end HeatKernel.ClassicalGroups
