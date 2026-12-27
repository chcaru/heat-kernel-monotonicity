/-
Infinitesimal conjugation. A smooth extension of a class function
is constant on conjugation paths through group points. The extension
need not be invariant off the group.
-/
import FirstFoot.GeometricJet

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Matrix

structure Extension (K : SU n → ℝ) (F : Mat n → ℂ) : Prop where
  smooth : ContDiff ℝ 2 F
  values : ∀ g : SU n, F g.val = (K g:ℂ)
  central : ClassFunction K

variable {K : SU n → ℝ} {F : Mat n → ℂ} {M X Y : Mat n}

theorem Extension.conjugate (h : Extension K F)
    (hM : M ∈ specialUnitaryGroup (Fin n) ℂ) {U : Mat n} (hu : U ∈ unitary (Mat n)) :
    F (U * M * star U) = F M := by
  have he : U * M * star U ∈ specialUnitaryGroup (Fin n) ℂ := by
    obtain ⟨hm,hd⟩ := mem_specialUnitaryGroup_iff.mp hM
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨(unitary _).mul_mem ((unitary _).mul_mem hu hm) ?_,?_⟩
    · exact ⟨by rw [star_star,hu.2],by rw [star_star,hu.1]⟩
    rw [det_mul,det_mul,hd,mul_one,← det_mul,hu.2,det_one]
  have ha := h.central ⟨_,he⟩ ⟨_,hM⟩ ⟨U,hu⟩ (by
    change U * M * star U * U = U * M
    rw [mul_assoc,hu.1,mul_one])
  exact (h.values ⟨_,he⟩).trans ((congrArg Complex.ofReal ha).trans (h.values ⟨_,hM⟩).symm)

def orbit (M Y : Mat n) (r : ℝ) :=
  NormedSpace.exp (r • Y) * M * NormedSpace.exp (r • (-Y))

def bracket (Y M : Mat n) := Y * M - M * Y

theorem orbit_zero (M Y : Mat n) : orbit M Y 0 = M := by simp [orbit]

theorem orbit_deriv (M Y : Mat n) (r : ℝ) :
    HasDerivAt (orbit M Y) (bracket Y (orbit M Y r)) r := by
  refine ((((hasDerivAt_exp_smul_const' Y r).mul_const M).mul
    (hasDerivAt_exp_smul_const (-Y) r))).congr_deriv ?_
  simp only [bracket,orbit,mul_neg,mul_assoc,sub_eq_add_neg]

theorem orbit_accel (M Y : Mat n) :
    HasDerivAt (fun r => bracket Y (orbit M Y r)) (bracket Y (bracket Y M)) 0 := by
  have hd := orbit_deriv M Y 0
  rw [orbit_zero] at hd
  exact (hd.const_mul Y).fun_sub (hd.mul_const Y)

theorem Extension.orbit_constant (h : Extension K F)
    (hM : M ∈ specialUnitaryGroup (Fin n) ℂ) (hy : star Y = -Y) (r : ℝ) :
    F (orbit M Y r) = F M := by
  letI : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hu : NormedSpace.exp (r • Y) ∈ unitary (Mat n) := by
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff,star_smul,hy,star_trivial,smul_neg]
  have he := h.conjugate hM hu
  rw [NormedSpace.star_exp,star_smul,star_trivial,hy] at he
  exact he

theorem Extension.square_by_bracket (h : Extension K F)
    (hM : M ∈ specialUnitaryGroup (Fin n) ℂ) (hy : star Y = -Y)
    (he : bracket Y M = M * X) :
    square F M X = fderiv ℝ F M (M*X*X - bracket Y (M*X)) := by
  have hd := secondOn_eq h.smooth (v := fun r => bracket Y (orbit M Y r))
    (orbit_deriv M Y) (orbit_accel M Y)
  rw [orbit_zero,he] at hd
  have hz : secondOn F (orbit M Y) = 0 := by
    simp only [secondOn,h.orbit_constant hM hy,iteratedDeriv_succ,iteratedDeriv_zero]
    simp
  rw [square_eq h.smooth,map_sub]
  rw [hz,acceleration] at hd
  rw [acceleration,eq_neg_of_add_eq_zero_left hd.symm]
  abel

end
end HeatKernel.FirstFoot.Geometric
