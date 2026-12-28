/-
A radial profile is an ordinary smooth function of finitely many
power sums. Its lift is an ambient C² function of the matrix entries.
-/
import ClassicalGroups.RadialIdentity

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

def sums {r : ℕ} (m : ℕ) (x : Coord r) : Coord m := fun i => pS x (i.val+1)

def Profile {r : ℕ} (f : Coord r → ℝ) : Prop :=
  ∃ (m : ℕ) (F : Coord m → ℝ), ContDiff ℝ 2 F ∧ ∀ x, F (sums m x) = f x

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {f : Coord M.r → ℝ}

def value (f : Coord M.r → ℝ) (P : M.El) := f (coords (M.angles 1 P))

def adjusted (m : ℕ) (F : Coord m → ℝ) (x : Coord m) :=
  F (fun i => x i - M.G.extra / 2)

omit [FiniteDimensional ℂ E] in
theorem adjusted_smooth {m} {F : Coord m → ℝ} (hf : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (M.adjusted m F) :=
  hf.comp (show ContDiff ℝ 2 (fun x : Coord m => fun i => x i - M.G.extra / 2) by fun_prop)

theorem profile_eq {m} {F : Coord m → ℝ} (e : ∀ x, F (sums m x) = f x)
    (P Q : M.El) : M.adjusted m F (M.summary m (P⁻¹ * Q)) = f (coords (M.angles P Q)) := by
  simp only [adjusted,summary,M.moment_angles,liftS,add_sub_cancel_right]
  exact e _

theorem profile_value {m} {F : Coord m → ℝ} (e : ∀ x, F (sums m x) = f x) :
    M.adjusted m F ∘ M.summary m = M.value f := by
  funext P
  simpa only [inv_one,one_mul] using! M.profile_eq e 1 P

theorem profile_regular (h : Profile f) : Regular 2 (M.value f) := by
  obtain ⟨m,F,hF,e⟩ := h
  rw [← M.profile_value e]
  exact regular_chain (u := fun i : Fin m => fun P => Polar.moment P (i.val+1))
    (M.adjusted_smooth hF) (fun _ => moment_reg _)

theorem profile_turn (h : Profile f) (b : Frame M.T M.r M.G.extra) (θ : Coord M.r) :
    M.value f (b.rotate θ) = f (coords θ) := by
  obtain ⟨m,F,_,e⟩ := h
  rw [← M.profile_value e,Function.comp_apply,M.summary_rotate]
  simp only [adjusted,stats,mAngle,liftS,add_sub_cancel_right]
  exact e _

theorem profile_lap (h : Profile f) {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Op E} (hX : Axes M.T X) (b : Frame M.T M.r M.G.extra) (θ : Coord M.r) :
    lap M.G.jacobian (f ∘ coords) θ = M.G.jacobian θ *
      hX.laplacian (M.value f) (b.rotate θ) := by
  obtain ⟨m,F,hF,e⟩ := h
  have he : M.adjusted m F ∘ M.stats m = f ∘ coords := by
    funext u
    simp only [Function.comp_apply,adjusted,stats,mAngle,liftS,add_sub_cancel_right]
    exact e _
  rw [← he,← M.profile_value e,M.radial_identity hX (M.adjusted_smooth hF)]
end Model

end Polar
end
end HeatKernel.ClassicalGroups
