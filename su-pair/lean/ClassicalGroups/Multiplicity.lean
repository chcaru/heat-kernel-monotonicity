/-
Critical orbits are indexed by the multiplicity of positive pairs.
-/
import ClassicalGroups.Binary

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {P Q : M.El}

def x (P : M.El) := coords (M.angles 1 P)
def multi (P : M.El) := ones (M.x P)

theorem turn (P : M.El) : (M.frame 1 P).rotate (M.angles 1 P) = P := by
  simpa using M.rotate_angles 1 P

theorem phase_zero (hp : P * P = 1) : ∀ i, sin (M.angles 1 P i) = 0 := by
  rw [← rotate_square (M.frame 1 P) _,M.turn,hp]

theorem binary (hp : P * P = 1) : Binary (M.x P) :=
  binary_coords (M.phase_zero hp)

theorem multi_le (P : M.El) : M.multi P ≤ M.r := ones_le _

theorem count_pos (hp : P * P = 1) : ∑ i, M.x P i = (M.multi P : ℝ) := ones_eq (M.binary hp)

theorem sum_x (P : M.El) : moment P 1 = (∑ i, M.x P i) + M.G.extra / 2 := by
  have h := congrFun (M.moment_angles 1 P) 1
  simpa only [inv_one,one_mul,liftS,pS,pow_one,x] using h

theorem trace_plus (hp : P * P = 1) :
    tr (B P) = ((2*M.multi P + M.G.extra : ℕ) : ℂ) := by
  have h := tr_B P 1
  rw [pow_one,M.sum_x,M.count_pos hp] at h
  rw [h]; push_cast; ring

theorem trace_minus (hp : P * P = 1) :
    tr (1 - B P) = ((2*(M.r - M.multi P) : ℕ) : ℂ) := by
  rw [map_sub,tr_one,M.dim,M.trace_plus hp]
  push_cast [Nat.cast_sub (M.multi_le _)]
  ring

theorem conj_iff (hp : P * P = 1) (hq : Q * Q = 1) :
    IsConj P Q ↔ M.multi P = M.multi Q := by
  constructor
  · rintro h
    obtain ⟨g,e⟩ := isConj_iff.mp h
    have he : B Q = rep g * B P * star (rep g) := by
      rw [← e,B,B,blockOp,blockOp,rep_mul,rep_mul,rep_inv,star_mul,star_star,star_mul]
      simp only [mul_smul_comm,smul_mul_assoc,two_smul,mul_add,add_mul,mul_one,rep_right,mul_assoc]
    have hh : tr (B Q) = tr (B P) := by
      rw [he,tr_cycle,rep_left,one_mul]
    rw [M.trace_plus hp,M.trace_plus hq] at hh
    norm_cast at hh
    omega
  intro he
  obtain ⟨σ,hs⟩ := reorder (M.binary hp) (M.binary hq) he
  have h (i) : cis (M.angles 1 P i) = cis (M.angles 1 Q (σ i)) := by
    apply Complex.ext
    · have hi := hs i
      simp only [x,coords,Function.comp_apply,point] at hi
      rw [cis_re,cis_re]
      linarith
    simp only [cis,Complex.exp_ofReal_mul_I_im,M.phase_zero hp,M.phase_zero hq]
  have hm := match_frames M.rank_pos (M.frame 1 P) (M.frame 1 Q) (by rw [M.turn,hp]) σ h
  rwa [M.turn,M.turn] at hm
end Model

end Polar
end
end HeatKernel.ClassicalGroups
