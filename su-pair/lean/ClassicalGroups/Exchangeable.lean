/-
Permutation symmetry of the first and second derivatives on the diagonal.
-/
import ClassicalGroups.Jet

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {f : Vec n → ℝ}

def Sym (f : Vec n → ℝ) := ∀ x : Vec n, ∀ p : Equiv.Perm (Fin n), f (x ∘ p) = f x

theorem Sym.first (hs : Sym f) (hf : ContDiff ℝ 2 f) (p : Equiv.Perm (Fin n)) (x v : Vec n) :
    fderiv ℝ f (x ∘ p) (v ∘ p) = fderiv ℝ f x v := by
  have hd := hf.differentiable (by norm_num)
  have e : (fun r : ℝ => f (x ∘ p + r • (v ∘ p))) = fun r => f (x + r • v) :=
    funext fun r => hs (x + r • v) p
  have ha := d_line hd (x ∘ p) (v ∘ p) 0
  rw [e] at ha
  simpa only [zero_smul,add_zero] using ha.unique (d_line hd x v 0)

theorem Sym.second (hs : Sym f) (hf : ContDiff ℝ 2 f) (p : Equiv.Perm (Fin n)) (v w : Vec n) :
    second f 0 (v ∘ p) (w ∘ p) = second f 0 v w := by
  have he : (fun r : ℝ => fderiv ℝ f (0 + r • (v ∘ p)) (w ∘ p)) =
      fun r : ℝ => fderiv ℝ f (0 + r • v) w :=
    funext fun r => hs.first hf p (0 + r • v) w
  have hh := d_field hf 0 (v ∘ p) (w ∘ p) 0
  rw [he] at hh
  simpa only [zero_smul,add_zero] using hh.unique (d_field hf 0 v w 0)

def ei (i : Fin n) : Vec n := Pi.single i 1

theorem sum_vector (x : Vec n) : ∑ i, x i • ei i = x := by
  ext j
  rw [Finset.sum_apply,sum_eq_single j]
  · simp [ei]
  · intro i _ hi
    simp [ei,Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

theorem perm_unit (p : Equiv.Perm (Fin n)) (i) : ei i ∘ p = ei (p.symm i) := by
  ext j
  simp [ei,Pi.single_apply,Equiv.eq_symm_apply]

theorem transport {a b i j : Fin n} (hab : a ≠ b) (hi : i ≠ j) :
    ∃ p : Equiv.Perm (Fin n), p.symm a = i ∧ p.symm b = j := by
  let σ := Equiv.swap a i
  have h : σ a = i := Equiv.swap_apply_left _ _
  have h' : σ b ≠ i := h ▸ σ.injective.ne hab.symm
  refine ⟨(σ.trans (Equiv.swap (σ b) j)).symm,?_,?_⟩
  · simp [h,Equiv.swap_apply_of_ne_of_ne h'.symm hi]
  · simp
end
end HeatKernel.FirstFoot.Transitions
