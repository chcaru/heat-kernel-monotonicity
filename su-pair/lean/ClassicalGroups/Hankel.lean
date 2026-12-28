/-
Absolutely convergent Cauchy-Binet expansion over integer frequencies.
-/
import ClassicalGroups.IntegerJets

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Six

open Family

variable {n : ℕ}

theorem independent {f : Fin n → ℤ → ℝ} {a : Fin n → ℝ} (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun v : Fin n → ℤ => ∏ i, f i (v i)) (∏ i, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := h 0
    have h1 := ih (f := fun i => f i.succ) (a := fun i => a i.succ) fun i => h i.succ
    have hs := h0.summable.norm.mul_of_nonneg h1.summable.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rw [← (Fin.consEquiv (n := n) (fun _ => ℤ)).hasSum_iff,Fin.prod_univ_succ a]
    refine (h0.mul h1 ?_).congr_fun ?_
    · apply Summable.of_norm
      simp only [norm_mul]
      exact hs
    · intro p
      simp [Fin.prod_univ_succ,Fin.consEquiv]

theorem expand {A : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → Fin n → ℤ → ℝ}
    (h : ∀ i j, HasSum (a i j) (A i j)) :
    HasSum (fun v : Fin n → ℤ => (Matrix.of fun i j => a i j (v j)).det) A.det := by
  let g (p : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :=
    ((Equiv.Perm.sign p:ℤ):ℝ) * ∏ i, a (p i) i (v i)
  let f (p : Equiv.Perm (Fin n)) := ((Equiv.Perm.sign p:ℤ):ℝ) * ∏ i, A (p i) i
  have hp (p : Equiv.Perm (Fin n)) : HasSum (g p) (f p) :=
    (independent (f := fun i => a (p i) i) (a := fun i => A (p i) i)
      fun i => h (p i) i).mul_left _
  rw [Matrix.det_apply']
  refine (hasSum_sum (s := univ) (f := g) (a := f) fun p _ => hp p).congr_fun ?_
  intro v
  rw [Matrix.det_apply']
  rfl

variable {W A : ℤ → Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}

theorem sum_det (h : ∀ i j, HasSum (fun k => W k i * A k j) (D i j)) :
    HasSum (fun v : Fin n → ℤ => (∏ i, W (v i) i) * (Matrix.of (A ∘ v)).det) D.det := by
  have he := expand (A := D.transpose) (a := fun j i k => W k i * A k j) (fun j i => h i j)
  rw [Matrix.det_transpose] at he
  apply he.congr_fun
  intro v
  symm
  rw [← Matrix.det_transpose]
  exact Matrix.det_mul_column (fun i => W (v i) i) (Matrix.of (A ∘ v))

theorem sum_perm (h : ∀ i j, HasSum (fun k => W k i * A k j) (D i j))
    (σ : Equiv.Perm (Fin n)) : HasSum (fun v : Fin n → ℤ =>
      (Equiv.Perm.sign σ • (∏ i, W (v (σ i)) i)) * (Matrix.of (A ∘ v)).det) D.det := by
  have he := ((σ.symm.arrowCongr (Equiv.refl ℤ)).hasSum_iff).mpr (sum_det h)
  refine he.congr_fun fun v => ?_
  symm
  change (∏ i, W (v (σ i)) i) * ((Matrix.of (A ∘ v)).submatrix σ id).det = _
  rw [Matrix.det_permute,Units.smul_def,zsmul_eq_mul]
  ring

theorem binet_sum (h : ∀ i j, HasSum (fun k => W k i * A k j) (D i j)) :
    HasSum (fun v : Fin n → ℤ => (Matrix.of (W ∘ v)).det * (Matrix.of (A ∘ v)).det)
      (n.factorial * D.det) := by
  have hs := hasSum_sum (s := univ) (f := fun σ (v : Fin n → ℤ) =>
    (Equiv.Perm.sign σ • (∏ i, W (v (σ i)) i)) * (Matrix.of (A ∘ v)).det)
    (a := fun _ => D.det) (fun σ _ => sum_perm h σ)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at hs
  exact hs.congr_fun fun v => by rw [Matrix.det_apply,Finset.sum_mul]; rfl
end Six
end
end HeatKernel.ClassicalGroups
