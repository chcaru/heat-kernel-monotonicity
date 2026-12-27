/-
The character series defines a real class function of the matrix,
independent of the eigenbasis, the turns and their ordering.
-/
import FirstFoot.WeylPoisson
import FirstFoot.WeylDenominator
import FirstFoot.WeylOrigin

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

open Turns (SU Mat Coordinates)

variable {t : ℝ}

def density (t : ℝ) (g : SU n) := (Weyl.kernel t (Turns.coordinates g.property).choose).re

theorem density_eq (hn : 0 < n) (ht : 0 < t) :
    density (n := n) t = Turns.value (π^2/t) := by
  funext g
  have hu := (Turns.coordinates g.property).choose_spec
  rw [density,heat_eq hn ht hu.1,Complex.ofReal_re,Turns.value_eq _ _ hu]

theorem density_spec (hn : 0 < n) (ht : 0 < t) (g : SU n) (hu : Coordinates g.val u) :
    Weyl.kernel t u = (density t g:ℂ) := by
  rw [density_eq hn ht,heat_eq hn ht hu.1,Turns.value_eq _ _ hu]

theorem density_conjugate (hn : 0 < n) (ht : 0 < t)
    (g h : SU n) (U : unitary (Mat n))
    (he : g.val * (U : Mat n) = (U : Mat n) * h.val) : density t g = density t h := by
  rw [density_eq hn ht]
  exact Turns.value_conjugate _ _ _ U he

theorem singular (t : ℝ) (u : Vec n) {m : Fin n → ℤ} (h : ¬Function.Injective m) :
    summand t u m = 0 := by
  have hv : vandermonde m = 0 := by
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,he,hij⟩ := h
    unfold vandermonde
    apply Matrix.det_zero_of_column_eq hij
    intro k
    simp [he]
  rw [summand,dimension,hv,zero_div,zero_mul,zero_mul]

theorem permute_summand (ht : 0 < t) (u : Vec n) (m : Fin n → ℤ)
    (p : Equiv.Perm (Fin n)) : summand t u (m ∘ p) = summand t u m := by
  have he : orbit (π^2/t) u (m ∘ p) = orbit (π^2/t) u m := by
    unfold orbit
    exact Equiv.sum_comp (Equiv.mulLeft p) (fun q => mode (π^2/t) u (m ∘ q))
  have h := spectral_identity (π^2/t) u (m ∘ p)
  rw [he,show (∑ i, (m ∘ p) i) = ∑ i, m i from Equiv.sum_comp p m,← spectral_identity,reciprocal ht] at h
  exact mul_left_cancel₀ (multiplier_ne _ _) h

end
end HeatKernel.FirstFoot.Weyl
