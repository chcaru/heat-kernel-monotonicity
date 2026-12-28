/-
The first central element and the confluent character formula on its full torus fiber.
-/
import MetricHeat
import FirstFoot.WeylOrigin

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

open Gaussian Lattice

def lift (b : Fin n) (j : ℤ) : Vec n :=
  move (fun _ => (j:ℝ)/n) (fun i => if i = b then -j else 0)

theorem lift_sum (b : Fin n) (j : ℤ) : ∑ i, lift b j i = 0 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos b))
  simp [lift,move,sum_add_distrib]
  field_simp
  ring

def root (n : ℕ) (j : ℤ) := Turns.phase ((j:ℝ)/n)

def scalar (b : Fin n) (j : ℤ) : SU n := ⟨point (lift b j),point_special (lift_sum b j)⟩

theorem lift_phase (b : Fin n) (j : ℤ) (i : Fin n) : Turns.phase (lift b j i) = root n j :=
  same_phase.mpr ⟨_,rfl⟩

theorem scalar_eq (b : Fin n) (j : ℤ) :
    (scalar b j).val = root n j • (1 : Mat n) := by
  change Matrix.diagonal (Turns.phase ∘ lift b j) = _
  ext i k
  by_cases h : i = k <;> simp [h,lift_phase]

theorem density_lift (b : Fin n) (j : ℤ) (ht : 0 < t) :
    kernel t (lift b j) = (density t (scalar b j) : ℂ) :=
  density_spec (Fin.pos b) ht _ ⟨lift_sum b j,1,by simp [scalar]⟩

theorem power_sum {ι : Type} {z : ℂ} (hz : z ≠ 0) (m : ι → ℤ) (s : Finset ι) :
    ∏ i ∈ s, z ^ m i = z ^ (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ hz]

theorem lift_jets (b : Fin n) (j : ℤ) (m : Fin n → ℤ) :
    (jets (lift b j) m).det = root n j ^ (∑ i, m i) * (jets 0 m).det := by
  have hn : root n j ≠ 0 := Complex.exp_ne_zero _
  rw [← power_sum hn,← Matrix.det_mul_column]
  congr 1
  ext i k
  have he : orders (lift b j) = orders (0 : Vec n) :=
    (orders_move _ _).trans ((orders_const _).trans (orders_const _).symm)
  simp only [jets,Matrix.of_apply,he,Pi.zero_apply,osc_zero,mul_one]
  simp only [← oscillation_zpow,zeta_phase,lift_phase,mul_comm]
theorem stair_sum (n : ℕ) : ∑ i, staircase n i = (Weyl.degree n : ℤ) := by
  simpa [staircase] using congrArg ((↑) : ℕ → ℤ) (degree_sum n)

theorem lift_character (b : Fin n) (j : ℤ) (m : Fin n → ℤ) :
    character (lift b j) m = root n j ^ ((∑ i, m i) - (Weyl.degree n : ℤ)) * dimension m := by
  have hn : root n j ≠ 0 := Complex.exp_ne_zero _
  rw [character_ratio (lift_sum b j),lift_jets,lift_jets,stair_sum,← character_origin,
    character_ratio (show ∑ i, (0 : Vec n) i = 0 by simp),zpow_sub₀ hn]
  ring

def size (m : Fin n → ℤ) := (dimension m).re

theorem dimension_real (m : Fin n → ℤ) : (size m : ℂ) = dimension m := by
  apply Complex.conj_eq_iff_re.mp
  simp [dimension,vandermonde_product]

theorem center_term (b : Fin n) (j : ℤ) (m : Fin n → ℤ) (t : ℝ) :
    summand t (lift b j) m = root n j ^ ((∑ i, m i) - (Weyl.degree n : ℤ)) *
      ((size m ^ 2 * exp (-t * casimir m) : ℝ):ℂ) := by
  rw [summand,lift_character,Complex.ofReal_mul,Complex.ofReal_pow,dimension_real]
  ring
end
end HeatKernel.FirstFoot.Transitions
