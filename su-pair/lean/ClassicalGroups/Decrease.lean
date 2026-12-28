/-
Paper 02, Theorem 1.1(1) for the real orthogonal and compact symplectic
groups. Decreases includes existence, uniqueness, positivity and mass one.
The metric is the length metric of the defining representation.
-/
import ClassicalGroups.Tangent

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

open MeasureTheory

def Decreases (M : Model E) : Prop :=
  (∃ (d : ℕ) (X : Fin d → Op E), Axes M.T X) ∧
  (∀ (d : ℕ) (X : Fin d → Op E) (h : Axes M.T X) (P : M.El),
    Kernel h P (fun t => M.heat t P) ∧
    ∀ K, Kernel h P K → ∀ t : ℝ, 0 < t → K t = M.heat t P) ∧
  (∀ (P Q : M.El), IsLeast {L | ∃ γ, γ 0 = P ∧ γ 1 = Q ∧ M.LengthLE γ L} (M.dist P Q)) ∧
  (∀ (t : ℝ), 0 < t → ∀ P : M.El, (∀ Q, 0 < M.heat t P Q) ∧
    (∫ Q, M.heat t P Q ∂probability M.T) = 1) ∧
  (letI := M.metric
   ∀ (t : ℝ), 0 < t → ∀ (R : ℝ) (hR : 0 ≤ R) (γ : Set.Icc (0:ℝ) R → M.El),
     Isometry γ → StrictAnti (fun s => M.heat t (γ ⟨0,le_rfl,hR⟩) (γ s)))

theorem Model.decreases (M : Model E) : Decreases M :=
  ⟨M.T.axes,fun _ _ h P => ⟨M.fundamental h P,fun _ hk _ ht => M.unique h hk ht⟩,
    M.intrinsic,fun _ ht P => ⟨M.heat_pos ht P,M.mass ht P⟩,
    fun _ ht _ hR => M.every_isometry ht hR⟩

theorem specialOrthogonal (n : ℕ) (hn : 2 ≤ n) : Decreases (SO hn) :=
  (SO hn).decreases

theorem compactSymplectic (r : ℕ) (hr : 1 ≤ r) : Decreases (Sp hr) :=
  (Sp hr).decreases
end Polar
end
end HeatKernel.ClassicalGroups
