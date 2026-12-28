/-
Concrete models. Orthogonal elements are real unitary maps with
determinant one. Symplectic elements are the unitary maps preserving
the standard skew form. The determinant condition there is automatic.
-/
import ClassicalGroups.Intrinsic

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open Family

variable {n r : ℕ}

abbrev V (ι : Type*) := EuclideanSpace ℂ ι

def realForm (n : ℕ) : Anti (V (Fin n)) where
  act x := WithLp.toLp 2 (fun i => conj (x i))
  sign := 1
  parity := Or.inl rfl
  add x y := by ext i; simp
  smul a x := by ext i; simp
  form x y := by simp [PiLp.inner_apply,RCLike.inner_apply]
  square x := by ext i; simp

abbrev H (r : ℕ) := V (Fin r ⊕ Fin r)

def J {r : ℕ} (x : H r) : H r := WithLp.toLp 2
  (Sum.elim (fun i => -conj (x (.inr i))) (fun i => conj (x (.inl i))))

def sympForm (r : ℕ) : Anti (H r) where
  act := J
  sign := -1
  parity := Or.inr rfl
  add x y := by ext i; cases i <;> simp [J,add_comm]
  smul a x := by ext i; cases i <;> simp [J]
  form x y := by
    simp [PiLp.inner_apply,RCLike.inner_apply,J,Fintype.sum_sum_type,add_comm]
  square x := by ext i; cases i <;> simp [J]

def SO (hn : 2 ≤ n) : Model (V (Fin n)) where
  G := if n % 2 = 0 then .evenSO else .oddSO
  r := n / 2
  T := realForm n
  rank_pos := by omega
  dim := by
    rw [finrank_euclideanSpace,Fintype.card_fin]
    split <;> simp [extra] <;> omega
  kind := by split <;> simp [realForm]

def Sp (hr : 1 ≤ r) : Model (H r) where
  G := .compactSp
  r := r
  T := sympForm r
  rank_pos := hr
  dim := by simp [H,V,extra,two_mul]
  kind := by simp [sympForm]

theorem SO_iff (hn : 2 ≤ n) (U : Motion (V (Fin n))) :
    U ∈ group (SO hn).T ↔ (∀ i j, (U (EuclideanSpace.single j 1) i).im = 0) ∧
      determinant U = 1 := by
  change (Respects (realForm n) U ∧ _) ↔ _
  apply and_congr_left'
  have he (j : Fin n) : (realForm n) (EuclideanSpace.single j 1) = EuclideanSpace.single j 1 := by
    ext i
    by_cases h : i = j <;> simp [realForm,h]
  constructor
  · intro h i j
    have hh := h (EuclideanSpace.single j 1)
    rw [he] at hh
    exact Complex.conj_eq_iff_im.mp (congrArg (fun x : V (Fin n) => x i) hh.symm)
  intro h
  apply respects_basis (EuclideanSpace.basisFun (Fin n) ℂ)
  intro j
  rw [EuclideanSpace.basisFun_apply,he]
  ext i
  exact (Complex.conj_eq_iff_im.mpr (h i j)).symm

def omega (x y : H r) : ℂ :=
  ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))

theorem omega_eq (x y : H r) : omega x y = ⟪(sympForm r) x,y⟫_ℂ := by
  simp only [omega,sympForm,J,PiLp.inner_apply,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,RCLike.inner_apply,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp
  ring

theorem Sp_iff (hr : 1 ≤ r) (U : Motion (H r)) :
    U ∈ group (Sp hr).T ↔ ∀ x y, omega (U x) (U y) = omega x y := by
  change (Respects (sympForm r) U ∧ _) ↔ _
  simp only [omega_eq]
  constructor
  · rintro ⟨h,_⟩ x y
    rw [← h,U.inner_map_map]
  intro h
  have he : Respects (sympForm r) U := by
    intro x
    apply ext_inner_right ℂ
    intro v
    obtain ⟨y,rfl⟩ := U.surjective v
    rw [U.inner_map_map,h]
  refine ⟨he,?_⟩
  obtain ⟨A,hA⟩ := Packet.full he
  have hz : A.n = 0 := by
    by_contra hn
    have hh := (sympForm r).fixed_sign A.n_real hn
    norm_num [sympForm] at hh
  rw [A.det he hA,hz]
  simp [countAxis]
end Polar
end
end HeatKernel.ClassicalGroups
