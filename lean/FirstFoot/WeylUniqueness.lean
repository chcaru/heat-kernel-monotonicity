/-
The character moments determine a continuous symmetric phase function
on every trace-zero list, including all multiplicity patterns.
-/
import FirstFoot.WeylPeriodic
import FirstFoot.WeylAnti
import FirstFoot.WeylFourierUnique
import FirstFoot.WeylMoment

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

theorem chart_cont (b : Fin n) : Continuous (chart b) := frame_cont b 1

theorem alternant_cont (m : Fin n → ℤ) : Continuous (alternant m) := by
  simp_rw [show alternant m = fun x => ∑ p : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign p:ℤ):ℂ) * wave (m ∘ p) x from funext (alternant_sum m)]
  exact continuous_finsetSum _ fun p _ => continuous_const.mul (wave_cont _)

def residual (t : ℝ) (H : Vec n → ℂ) (u : Vec n) := H u * delta u - numerator t u

theorem residual_tests (b : Fin n) (ht : 0 < t) {H : Vec n → ℂ} (hc : Continuous H)
    (ha : ∀ m : Fin n → ℤ, (∫ x, H (chart b x) * delta (chart b x) *
      conj (alternant m (chart b x)) ∂cube n) / (n.factorial:ℂ) = weight t m)
    (m : Fin n → ℤ) :
    (∫ x, residual t H (chart b x) * conj (alternant m (chart b x)) ∂cube n) = 0 := by
  have hd : Continuous (delta (n := n)) := alternant_cont _
  have hi : Integrable (fun x => H (chart b x) * delta (chart b x) *
      conj (alternant m (chart b x))) (cube n) :=
    cube_int (((hc.mul hd).mul (continuous_star.comp (alternant_cont m))).comp (chart_cont b))
  have he := (ha m).trans (moment_eq b ht m).symm
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [moment,div_left_inj' hf] at he
  simp only [residual,sub_mul,numerator_eq ht (chart_sum b _),← pair_clear b ht]
  rw [integral_sub hi (pair_int b ht m),he,sub_self]

theorem uniqueness (b : Fin n) (ht : 0 < t) {H : Vec n → ℂ} (hc : Continuous H)
    (hp : ∀ v w : Vec n, ∑ i, v i = 0 → ∑ i, w i = 0 →
      (∀ i, zeta (v i) = zeta (w i)) → H v = H w)
    (hs : ∀ v : Vec n, ∑ i, v i = 0 → ∀ p : Equiv.Perm (Fin n), H (v ∘ p) = H v)
    (ha : ∀ m : Fin n → ℤ, (∫ x, H (chart b x) * delta (chart b x) *
      conj (alternant m (chart b x)) ∂cube n) / (n.factorial:ℂ) = weight t m)
    (hu : ∑ i, u i = 0) : H u = kernel t u := by
  have hn : 0 < n := by have := b.isLt; omega
  have hr : Continuous (residual t H) :=
    (hc.mul (alternant_cont (staircase n))).sub (numerator_cont ht)
  have hs' : Alternating (residual t H) := by
    intro v hv p
    have he : ∑ i, (v ∘ p) i = 0 := (Equiv.sum_comp p v).trans hv
    rw [residual,residual,hs v hv,numerator_eq ht he,numerator_eq ht hv,
      kernel_perm hn ht hv,delta_perm]
    ring
  have he := anti_orthogonal b hr hs' (residual_tests b ht hc ha)
  have hp' : ∀ v w : Vec n, ∑ i, v i = 0 → ∑ i, w i = 0 →
      (∀ i, zeta (v i) = zeta (w i)) → residual t H v = residual t H w := by
    intro v w hv hw hw'
    rw [residual,residual,hp v w hv hw hw',delta_phase hw',numerator_phase hw']
  apply recover_walls hn ht hu hc.continuousAt
  intro v hv
  obtain ⟨w,hw,hw'⟩ := region_rep b hv
  rw [← numerator_eq ht hv,← sub_eq_zero,← residual,← hp' w v (region_sum hw) hv hw']
  exact he.zero_at hw fun x hx => hp' x w (region_sum hx) (region_sum hw)

end
end HeatKernel.FirstFoot.Weyl
