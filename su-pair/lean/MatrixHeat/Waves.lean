/-
Finite trigonometric polynomials. Both the denominator and the
localized tests belong to this algebra.
-/
import FirstFoot.WeylHeatTests

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {u : Vec n} {t : ℝ}

inductive Waves : (Vec n → ℂ) → Prop where
  | zero : Waves (fun _ => 0)
  | mode (p : Fin n → ℤ) : Waves (wave p)
  | add {P Q} : Waves P → Waves Q → Waves (fun u => P u + Q u)
  | scale {P} (c : ℂ) : Waves P → Waves (fun u => c * P u)

variable {P Q : Vec n → ℂ}

theorem Waves.cont (h : Waves P) : Continuous P := by
  induction h with
  | zero => exact continuous_const
  | mode p => exact wave_cont p
  | add _ _ hp hq => exact hp.add hq
  | scale _ _ hp => exact continuous_const.mul hp

theorem Waves.one : Waves (fun _ : Vec n => 1) := by
  have hz : wave (0 : Fin n → ℤ) = fun _ => 1 := by
    funext v
    simp [Weyl.wave,Weyl.oscillation,freq]
  rw [← hz]
  exact .mode _

theorem Waves.sum {ι : Type} (s : Finset ι) (P : ι → Vec n → ℂ) (h : ∀ i, Waves (P i)) :
    Waves (fun u => ∑ i ∈ s, P i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Waves.zero (n := n))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem Waves.shift (h : Waves P) (q : Fin n → ℤ) : Waves (fun u => P u * wave q u) := by
  induction h with
  | zero => simpa only [zero_mul] using (Waves.zero (n := n))
  | mode p => simpa only [wave_add] using Waves.mode (p+q)
  | add _ _ hp hq => simpa only [add_mul] using hp.add hq
  | scale c _ hp => simpa only [mul_assoc] using hp.scale c

theorem Waves.mul (h : Waves P) (h' : Waves Q) : Waves (fun u => P u * Q u) := by
  induction h' with
  | zero => simpa only [mul_zero] using (Waves.zero (n := n))
  | mode q => exact h.shift q
  | add _ _ hp hq => simpa only [mul_add] using hp.add hq
  | scale c _ hp => simpa only [mul_left_comm _ c] using hp.scale c

theorem Waves.pow (h : Waves P) (k : ℕ) : Waves (fun u => P u ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (Waves.one (n := n))
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem den_waves : Waves (n := n) delta := by
  have he := Waves.sum univ (fun p : Equiv.Perm (Fin n) => fun u =>
    ((Equiv.Perm.sign p:ℤ):ℂ) * wave (staircase n ∘ p) u)
    (fun p => (Waves.mode (staircase n ∘ p)).scale _)
  simpa only [show delta (n := n) = _ from funext (alternant_sum (staircase n))] using he

theorem peak_waves (v : Vec n) : Waves (fun u => (peak v u:ℂ)) := by
  simp only [peak,Complex.ofReal_sum]
  apply Waves.sum
  intro i
  let q : Fin n → ℤ := Pi.single i 1
  have ht := Waves.one.add ((((Waves.mode q).scale (conj (zeta (v i)))).add
    ((Waves.mode (-q)).scale (zeta (v i)))).scale (1/2))
  convert! ht using 1
  funext x
  have he := Complex.add_conj (matchPhase (x i) (v i))
  simp only [matchPhase,map_mul,starRingEnd_self_apply,Complex.ofReal_mul,
    Complex.ofReal_ofNat] at he
  simp only [wave_neg,q,wave_single,matchPhase,Complex.ofReal_add,Complex.ofReal_one]
  linear_combination -1/2 * he

end
end HeatKernel.FirstFoot.MatrixHeat
