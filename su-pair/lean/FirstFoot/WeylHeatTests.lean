/-
A test for the group heat kernel. For each t, continuity and
conjugation invariance are required only at the target time.
For all times we use just the scalar heat equations and initial
values tested on the integer characters.
-/
import FirstFoot.WeylIdentification
import FirstFoot.WeylEvolution

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Turns

def HeatTests (b : Fin n) (K : ℝ → SU n → ℝ) : Prop :=
  ∀ p : Fin n → ℤ, let M := fun s => momentOf b p (K s)
    Tendsto M (𝓝[>] 0) (𝓝 (character 0 p)) ∧
    ∀ s : ℝ, 0 < s → HasDerivAt M (-(casimir p:ℂ) * M s) s

theorem density_tests (b : Fin n) : HeatTests b density := by
  intro p
  exact ⟨moment_initial b p,fun s hs => moment_heat b hs p⟩

theorem heat_unique (b : Fin n) (ht : 0 < t) {K : ℝ → SU n → ℝ}
    (hc : Continuous (K t)) (hf : ClassFunction (K t)) (h : HeatTests b K) :
    K t = density t := by
  apply identify b ht hc hf
  intro p
  exact evolution (h p).1 (h p).2 ht

end
end HeatKernel.FirstFoot.Weyl
