/-
Jacobi's formula along a differentiable SU(n) curve, using only the
permutation expansion at the identity. Derivatives are entrywise.
-/
import FirstFoot.UnitaryTurns
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv

open Matrix Finset Complex Filter
open scoped ComplexConjugate Topology

namespace HeatKernel.FirstFoot.Turns
noncomputable section

variable {n : ℕ} {g : ℝ → Mat n} {V : Mat n} {s : ℝ}

def VelocityAt (g : ℝ → Mat n) (V : Mat n) (s : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun r => g r i j) (V i j) s

theorem VelocityAt.left (h : VelocityAt g V s) (U : Mat n) :
    VelocityAt (fun r => U * g r) (U * V) s := by
  intro i j
  simp only [mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (h k j).const_mul (U i k)

/-- A nonidentity permutation cannot move just one index. -/
theorem other_move (p : Equiv.Perm (Fin n)) (hp : p ≠ 1) (i : Fin n) :
    ∃ j, j ≠ i ∧ p j ≠ j := by
  by_contra! h
  apply hp
  apply Equiv.ext
  intro j
  change p j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (p.injective (h _ hi))
  exact h j hj

theorem VelocityAt.det_one (h : VelocityAt g V s) (he : g s = 1) :
    HasDerivAt (fun r => (g r).det) V.trace s := by
  have hh (p : Equiv.Perm (Fin n)) (_ : p ∈ univ) :=
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => h (p i) i)).const_mul
      (↑(↑(Equiv.Perm.sign p) : ℤ) : ℂ)
  have hd := HasDerivAt.fun_sum hh
  simp only [Matrix.det_apply']
  convert! hd using 1
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [he,Matrix.trace]
  intro p _ hp
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro i _
  obtain ⟨j,hj,hne⟩ := other_move p hp i
  rw [prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (by simp [he,one_apply,hne]),zero_smul]

theorem unit_column {A : Mat n} (ha : A ∈ specialUnitaryGroup (Fin n) ℂ) (j : Fin n) :
    ∑ i, normSq (A i j) = 1 := by
  have he := mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp ha).1
  have hj := congrArg (fun U : Mat n => U j j) he
  apply ofReal_injective
  rw [ofReal_sum,ofReal_one]
  simpa only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,star_def,
    mul_comm (conj _),mul_conj,one_apply_eq] using hj

/-- Only the imaginary part of this trace is needed to remove the common
phase. The full complex derivative vanishes since the determinant is one. -/
theorem VelocityAt.trace_zero (h : VelocityAt g V s)
    (hu : ∀ᶠ r in 𝓝 s, g r ∈ specialUnitaryGroup (Fin n) ℂ) :
    ∑ j, ∑ i, conj (g s i j) * V i j = 0 := by
  have ha := mem_specialUnitaryGroup_iff.mp hu.self_of_nhds
  have ho := mem_unitaryGroup_iff'.mp ha.1
  have hf := (h.left (star (g s))).det_one ho
  have he : (fun r => (star (g s) * g r).det) =ᶠ[𝓝 s] fun _ => (1:ℂ) := by
    filter_upwards [hu] with r hr
    rw [det_mul,star_eq_conjTranspose,det_conjTranspose,ha.2,
      (mem_specialUnitaryGroup_iff.mp hr).2,star_one,one_mul]
  have ht := hf.unique ((hasDerivAt_const s (1:ℂ)).congr_of_eventuallyEq he)
  simpa only [Matrix.trace,diag_apply,star_eq_conjTranspose,mul_apply,
    conjTranspose_apply,star_def] using ht

end
end HeatKernel.FirstFoot.Turns
