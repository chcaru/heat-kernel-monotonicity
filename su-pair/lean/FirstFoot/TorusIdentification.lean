/-
The radial equation and a point-source limit force all character
moments, hence all values on the group. No spectral hypothesis on
the candidate is used.
-/
import FirstFoot.TorusCauchy
import FirstFoot.TorusProfile

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Torus
noncomputable section

open MeasureTheory Weyl
open Gaussian Wronskians Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Turns (SU)

variable {b : Fin n} {K : ℝ → SU n → ℝ}

theorem moments (h : Equation (profile b K)) (ht : 0 < t) (p : Fin n → ℤ) :
    HasDerivAt (fun s => momentOf b p (K s))
      (-(casimir p:ℂ) * momentOf b p (K t)) t := by
  let A := fun (σ : Equiv.Perm (Fin n)) (s : ℝ) =>
    ((Equiv.Perm.sign σ:ℤ):ℂ) * coefficient (relative b (p ∘ σ)) (profile b K s)
  have hd (σ : Equiv.Perm (Fin n)) (_ : σ ∈ univ) :
      HasDerivAt (A σ) (-(casimir p:ℂ) * A σ t) t := by
    have he := evolve h ht (profile_periodic b K t) (relative b (p ∘ σ))
    rw [casimir_relative,casimir_permute] at he
    unfold A
    rw [mul_left_comm]
    exact he.const_mul _
  have hm (s : ℝ) (hs : 0 < s) :
      momentOf b p (K s) = (∑ σ, A σ s) / (n.factorial:ℂ) :=
    moment_as_sum b K s (h.space s hs).continuous p
  refine (((HasDerivAt.fun_sum (u := univ) hd).div_const (n.factorial:ℂ)).congr_of_eventuallyEq
    ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact hm s hs
  · rw [hm t ht,← mul_sum,mul_div_assoc]

theorem tests (h : Equation (profile b K)) (hi : PointSource b K) : HeatTests b K :=
  fun p => ⟨initial_moments hi p,fun _ ht => moments h ht p⟩

theorem identify (ht : 0 < t) (hc : Continuous (K t)) (hf : ClassFunction (K t))
    (h : Equation (profile b K)) (hi : PointSource b K) :
    K t = density t :=
  heat_unique b ht hc hf (tests h hi)

end
end HeatKernel.FirstFoot.Torus
