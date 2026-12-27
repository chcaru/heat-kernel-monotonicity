/-
Clear the Weyl denominator pointwise, including the walls.
At a collision both ordinary alternants vanish.
-/
import FirstFoot.WeylDensity

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def wave (m : Fin n → ℤ) (u : Vec n) := ∏ i, oscillation (m i) (u i)

def alternant (m : Fin n → ℤ) (u : Vec n) :=
  (Matrix.of fun i j => oscillation (m i) (u j)).det

def delta (u : Vec n) := alternant (staircase n) u

theorem wave_norm (m : Fin n → ℤ) (u : Vec n) : ‖wave m u‖ = 1 := by
  simp [wave,norm_prod,norm_osc]

theorem alternant_sum (m : Fin n → ℤ) (u : Vec n) :
    alternant m u =
      ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p:ℤ):ℂ) * wave (m ∘ p) u := by
  rw [alternant,Matrix.det_apply']
  rfl

theorem oscillation_zpow (x : ℝ) (k : ℤ) : zeta x ^ k = oscillation k x := by
  simp only [zeta,oscillation,freq,← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem alternant_wall {i j : Fin n} (h : i < j) (hw : wall (u i-u j))
    (m : Fin n → ℤ) : alternant m u = 0 := by
  have hz : zeta (u i) = zeta (u j) := by
    apply sub_eq_zero.mp
    rw [(half_pair _ _).1,show sin (π*(u i-u j)) = 0 from hw]
    simp
  refine Matrix.det_zero_of_column_eq h.ne fun k => ?_
  simp only [Matrix.of_apply,← oscillation_zpow,hz]

theorem character_clear (hu : ∑ i, u i = 0) (m : Fin n → ℤ) :
    character u m * delta u = alternant m u := by
  by_cases hw : ∃ i j, i < j ∧ wall (u i-u j)
  · obtain ⟨i,j,h,h'⟩ := hw
    rw [delta,alternant_wall h h',alternant_wall h h',mul_zero]
  have he (i : Fin n) : orders u i = 0 :=
    sum_eq_zero (fun j _ => if_neg (fun hh => hw ⟨i,j,hh⟩))
  have hj (a : Fin n → ℤ) : alternant a u = (jets u a).det := by
    simp only [alternant,jets,he,pow_zero,one_mul]
  rw [character_ratio hu,delta,hj,hj,div_mul_cancel₀ _ (denominator_ne hu)]

end
end HeatKernel.FirstFoot.Weyl
