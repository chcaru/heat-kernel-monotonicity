/-
Morse-Bott theorem in the ambient matrix formulation, including explicit critical charts and Morse index.
-/
import ClassicalGroups.PathRegular

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

/-- Smoothness by ambient extension. At each stationary point simultaneous smooth
charts for the group and critical set identify the latter with a linear subspace.
The Hessian radical coincides both with this subspace under left translation and
with the actual velocities of curves in the critical set. -/
def MorseBott [FiniteDimensional ℂ E] {T : Anti E} (f : group T → ℝ) : Prop :=
  Regular ⊤ f ∧ ∀ P, Critical f P →
    ∃ L : Submodule ℝ (Op E), Straightens P {Q | Critical f Q} L ∧
      ∀ X : Op E, (Radical f P X ↔ X ∈ L) ∧
        (Radical f P X ↔ TangentTo {Q | Critical f Q} P X)

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t s : ℝ}

theorem path_bott (ht : 0 < t) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    MorseBott (M.deform t s) := by
  have hS : {Q | Critical (M.deform t s) Q} = {Q | Q * Q = 1} :=
    Set.ext fun Q => M.path_critical ht hs Q
  refine ⟨M.path_reg ht _,fun P hc => ?_⟩
  have hp := (M.path_critical ht hs P).mp hc
  rw [hS]
  refine ⟨offSpace P,involution_chart hp,fun X => ?_⟩
  have hr := (M.path_normal ht hs hp).radical (X := X) hp
  refine ⟨hr,hr.trans ⟨?_,fun h => squares_tangent h hp⟩⟩
  intro h
  obtain ⟨γ,hγ,e⟩ := orbit_curve hp h.1 h.2
  exact ⟨γ,hγ,e.mono (fun _ h => conj_square hp h)⟩

theorem bott (ht : 0 < t) : MorseBott (M.heat t 1) := by
  have he : M.deform t 1 = M.heat t 1 := by ext Q; simp [deform]
  rw [← he]
  exact M.path_bott ht (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

theorem index (ht : 0 < t) (P : M.El) (hc : Critical (M.heat t 1) P) :
    IsGreatest (NegativeDims (M.heat t 1) P)
      (if M.G = .compactSp then M.multi P * (2*M.multi P+1)
       else (2*M.multi P+M.G.extra).choose 2) ∧
    ∀ X, Radical (M.heat t 1) P X ↔ TangentTo {Q | IsConj P Q} P X := by
  have hp := (M.stationary ht P).mp hc
  have h := M.normal_heat hp ht
  refine ⟨?_,fun _ => h.orbit hp⟩
  simpa only [M.plus_dim hp,blockDim] using h.index hp
end Model

end Polar
end
end HeatKernel.ClassicalGroups
