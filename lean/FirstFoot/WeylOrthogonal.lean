/-
Vanishing of the Fourier integrals is preserved under multiplication
by trigonometric polynomials. All averages are on a compact set.
-/
import FirstFoot.WeylSymmetricCube

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

theorem wave_add (p q : Fin n → ℤ) (x : Vec n) :
    wave p x * wave q x = wave (p+q) x := by
  simp only [wave,← prod_mul_distrib,osc_add,Pi.add_apply]

theorem wave_neg (p : Fin n → ℤ) (x : Vec n) :
    wave (-p) x = conj (wave p x) := by
  simp only [wave,map_prod,osc_conj,Pi.neg_apply]

theorem wave_cont (p : Fin n → ℤ) : Continuous (wave p) := by
  unfold wave oscillation
  fun_prop

theorem wave_single (i : Fin n) (x : Vec n) :
    wave (Pi.single i 1) x = zeta (x i) := by
  rw [wave,prod_eq_single i]
  · simp [zeta]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,oscillation,freq]
  · simp

structure Orthogonal (b : Fin n) (F : Vec n → ℂ) : Prop where
  cont : Continuous F
  vanishes : ∀ p : Fin n → ℤ, (∫ x, F x * wave p x ∂symCube b) = 0

namespace Orthogonal
variable {b : Fin n} {F G : Vec n → ℂ}

theorem add (h : Orthogonal b F) (hg : Orthogonal b G) :
    Orthogonal b (fun x => F x + G x) := by
  refine ⟨h.cont.add hg.cont,fun p => ?_⟩
  simp only [add_mul]
  rw [integral_add (f := fun x => F x * wave p x) (g := fun x => G x * wave p x)
    (sym_int b (h.cont.mul (wave_cont p)))
    (sym_int b (hg.cont.mul (wave_cont p))),h.vanishes,hg.vanishes,add_zero]

theorem scale (h : Orthogonal b F) (c : ℂ) :
    Orthogonal b (fun x => c * F x) := by
  exact ⟨continuous_const.mul h.cont,fun p => by
    simp only [mul_assoc,integral_const_mul,h.vanishes,mul_zero]⟩

theorem shift (h : Orthogonal b F) (q : Fin n → ℤ) :
    Orthogonal b (fun x => F x * wave q x) := by
  exact ⟨h.cont.mul (wave_cont q),fun p => by
    simp only [mul_assoc,wave_add,h.vanishes]⟩

theorem sum_all (g : Fin n → Vec n → ℂ) (h : ∀ i, Orthogonal b (g i)) :
    Orthogonal b (fun x => ∑ i, g i x) := by
  refine ⟨continuous_finsetSum _ fun i _ => (h i).cont,fun p => ?_⟩
  simp only [sum_mul]
  rw [integral_finsetSum (f := fun i x => g i x * wave p x) univ (fun i _ => sym_int b ((h i).cont.mul (wave_cont p)))]
  exact sum_eq_zero fun i _ => (h i).vanishes p

theorem constant (h : Orthogonal b F) : (∫ x, F x ∂symCube b) = 0 := by
  have hz (x : Vec n) : wave 0 x = 1 := by simp [wave,oscillation,freq]
  simpa only [hz,mul_one] using h.vanishes 0

end Orthogonal

end
end HeatKernel.FirstFoot.Weyl
