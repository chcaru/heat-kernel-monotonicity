/-
Existence and uniqueness for the central heat equation in character
moments. The analytic identification with the geometric heat kernel
via Weyl integration and the Casimir formula is given in the paper.
-/
import FirstFoot.WeylHeatTests
import FirstFoot.WeylUniform
import FirstFoot.WeylCompact

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Turns

theorem density_cont (hn : 0 < n) (ht : 0 < t) : Continuous (density (n := n) t) := by
  apply descend ⟨0,hn⟩ (Complex.continuous_re.comp (polyHeat_cont hn ht))
  intro g x hx
  rw [Function.comp_apply,polyHeat_eq hn ht hx.1,density_spec hn ht g hx,Complex.ofReal_re]

def Solution (b : Fin n) (K : ℝ → SU n → ℝ) : Prop :=
  HeatTests b K ∧ ∀ s : ℝ, 0 < s → Continuous (K s) ∧ ClassFunction (K s)

theorem solution (b : Fin n) : Solution b density := by
  have hn : 0 < n := by have := b.isLt; omega
  exact ⟨density_tests b,fun _ hs => ⟨density_cont hn hs,density_conjugate hn hs⟩⟩

theorem solution_unique (b : Fin n) {K L : ℝ → SU n → ℝ}
    (hK : Solution b K) (hL : Solution b L) (ht : 0 < t) : K t = L t := by
  rw [heat_unique b ht (hK.2 t ht).1 (hK.2 t ht).2 hK.1,
    heat_unique b ht (hL.2 t ht).1 (hL.2 t ht).2 hL.1]

end
end HeatKernel.FirstFoot.Weyl
