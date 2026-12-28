/-
Existence of a compatible orthonormal eigenbasis. The determinant
condition removes the possible negative line, including at the cut locus.
-/
import ClassicalGroups.Enlarge

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {T : Anti E} {U : Motion E}

def determinant (U : Motion E) := LinearMap.det U.toLinearEquiv.toLinearMap

theorem det_eigen {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (z : ι → ℂ)
    (h : ∀ i, U (b i) = z i • b i) : determinant U = ∏ i, z i := by
  classical
  have hm : LinearMap.toMatrix b.toBasis b.toBasis U.toLinearEquiv.toLinearMap =
      Matrix.diagonal z := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change (b.toBasis.repr (U (b j))) i = _
    rw [h, map_smul,show b.toBasis.repr (b j) = _ from b.toBasis.repr_self j]
    by_cases he : i = j
    · subst i
      simp
    simp [he]
  rw [determinant, ← LinearMap.det_toMatrix b.toBasis,hm,Matrix.det_diagonal]

namespace Pairs

variable (A : Pairs T U)

theorem prod_roots : ∏ i, A.roots i = 1 := by
  rw [Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  have he := eig_unit (A.orth.ne_zero i) (A.action i)
  change A.z i * conj (A.z i) = _
  rw [Complex.mul_conj',he, Complex.ofReal_one,one_pow]

end Pairs

namespace Packet

variable [FiniteDimensional ℂ E] (A : Packet T U)

theorem full (h : Respects T U) : ∃ B : Packet T U, B.space = ⊥ := by
  let S := Set.range (fun B : Packet T U => B.size)
  have hs : S.Nonempty := ⟨_, Set.mem_range_self (empty T U)⟩
  have hb : BddAbove S := by
    refine ⟨Module.finrank ℂ E,?_⟩
    rintro _ ⟨B,rfl⟩
    exact B.bound
  obtain ⟨B,hB⟩ := Nat.sSup_mem hs hb
  refine ⟨B,?_⟩
  by_contra hn
  have hm : ¬∃ C : Packet T U, B.size < C.size := by
    rintro ⟨C,hc⟩
    exact hc.not_ge ((le_csSup hb (show C.size ∈ S from Set.mem_range_self C)).trans_eq hB.symm)
  apply hm
  obtain ⟨x,z,hx,hne,he⟩ := B.residual h hn
  by_cases ho : ⟪x,T x⟫_ℂ = 0
  · exact B.add_pair hx hne he ho
  obtain ⟨y,hy,hny,ht,ey⟩ := B.real_axis h hx hne he ho
  rcases eig_real h he ho with rfl|rfl
  · exact B.add_positive hy hny ht (by simpa using ey)
  exact B.add_negative hy hny ht (by simpa using ey)

def basis (h : A.space = ⊥) : OrthonormalBasis A.Index ℂ E :=
  OrthonormalBasis.mk A.orth (Submodule.orthogonal_eq_bot_iff.mp h).ge

theorem basis_eq (h : A.space = ⊥) (i : A.Index) : A.basis h i = A.cols i := by
  simp [basis]

theorem full_size (hs : A.space = ⊥) : A.size = Module.finrank ℂ E :=
  A.size_eq.trans (Module.finrank_eq_card_basis (A.basis hs).toBasis).symm

theorem det (h : Respects T U) (hs : A.space = ⊥) :
    determinant U = (-1:ℂ)^(countAxis A.n) := by
  rw [det_eigen (A.basis hs) A.phases (fun i => by rw [basis_eq]; exact A.eigen h i),
    Fintype.prod_sum_type]
  change (∏ i, A.list.roots i) * _ = _
  rw [A.list.prod_roots,one_mul,Fintype.prod_sum_type]
  simp [phases]

theorem oriented (h : Respects T U) (hs : A.space = ⊥) (hd : determinant U = 1) : A.n = 0 := by
  by_contra hn
  rw [A.det h hs,show countAxis A.n = 1 by simp [countAxis,hn]] at hd
  norm_num at hd

end Packet
end Polar
end
end HeatKernel.ClassicalGroups
