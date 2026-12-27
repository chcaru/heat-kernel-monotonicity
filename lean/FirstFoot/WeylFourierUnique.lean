/-
The Fourier tests determine a continuous phase function on
the image of every integration cube.
-/
import FirstFoot.WeylOrthogonal
import FirstFoot.WeylPeak

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

namespace Orthogonal

variable {b : Fin n} {F : Vec n → ℂ}

theorem match_term (h : Orthogonal b F) (v : Vec n) (i : Fin n) :
    Orthogonal b (fun x => F x * ((1 + (matchPhase (x i) (v i)).re : ℝ):ℂ)) := by
  let q : Fin n → ℤ := Pi.single i 1
  have ht := h.add (((h.shift q).scale (conj (zeta (v i)))).add
    ((h.shift (-q)).scale (zeta (v i))) |>.scale (1/2))
  convert! ht using 1
  funext x
  have he := Complex.add_conj (matchPhase (x i) (v i))
  simp only [matchPhase,map_mul,starRingEnd_self_apply,Complex.ofReal_mul,
    Complex.ofReal_ofNat] at he
  simp only [wave_neg,q,wave_single,matchPhase,Complex.ofReal_add,Complex.ofReal_one]
  linear_combination -F x/2 * he

theorem peak_mul (h : Orthogonal b F) (v : Vec n) :
    Orthogonal b (fun x => F x * (peak v x:ℂ)) := by
  simp only [peak,Complex.ofReal_sum,mul_sum]
  exact sum_all _ (h.match_term v)

theorem peak_pow (h : Orthogonal b F) (v : Vec n) (k : ℕ) :
    Orthogonal b (fun x => F x * (peak v x:ℂ)^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [pow_succ,← mul_assoc]
    exact ih.peak_mul v

theorem zero_at (h : Orthogonal b F) (hu : u ∈ region b)
    (hf : ∀ x ∈ region b, (∀ i, zeta (x i) = zeta (u i)) → F x = F u) :
    F u = 0 := by
  by_contra hn
  let c := conj (F u)
  let g := fun x => (c * F x).re
  have hg : Continuous g := Complex.continuous_re.comp (continuous_const.mul h.cont)
  refine peak_impossible b hg (peak_cont u) (peak_nonneg u) hu
    (peak_positive (by have := b.isLt; omega) u) ?_ ?_
  · intro x hx hw
    unfold g c
    rw [hf x hx (peak_equal hw),mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hn
  intro k
  have ha := (h.scale c).peak_pow u k
  have he := integral_re (sym_int b ha.cont)
  rw [ha.constant] at he
  change (∫ x, (c * F x * (peak u x:ℂ)^k).re ∂symCube b) = (0:ℂ).re at he
  simpa only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.zero_re] using! he

end Orthogonal

end
end HeatKernel.FirstFoot.Weyl
