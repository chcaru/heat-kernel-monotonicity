/-
Split into residue classes. A scalar periodized Gaussian carries the center of mass.
-/
import FirstFoot.WeylPeriod

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

def theta (B y v : ℝ) : ℝ := ∑' q : ℤ, exp (-B*(q+y-v)^2)

theorem period_term (hn : 0 < n) (ht : 0 < T) (hu : ∑ i, u i = 0)
    (j : Fin n) (q : ℤ) (v : ℝ) :
    exp (-(n*T)*v^2) * stretch (2*T*v) (levels T u) (q*n+↑j.val) =
      residue T u j * exp (-(n*T)*(q+j.val/(n:ℝ)-v)^2) := by
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [residue,← period ht hu q (j.val:ℤ)]
  simp only [stretch,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  conv_lhs => rw [← mul_assoc,← exp_add]
  conv_rhs => rw [← mul_assoc,← exp_add,mul_right_comm _ (levels T u _),← exp_add]
  congr 2
  field_simp
  ring

theorem theta_decomposition (hn : 0 < n) (ht : 0 < T) (hu : ∑ i, u i = 0) (v : ℝ) :
    exp (-(n*T)*v^2) * momentDet T u (2*T*v) =
    ∑ j : Fin n, residue T u j * theta (n*T) (j.val/(n:ℝ)) v := by
  letI : NeZero n := ⟨hn.ne'⟩
  let e := (Equiv.prodComm (Fin n) ℤ).trans (Int.divModEquiv n).symm
  have hp := (level_expansion ht hu (2*T*v)).mul_left (exp (-(n*T)*v^2))
  have hs := e.hasSum_iff.mpr hp
  rw [← hs.tsum_eq,hs.summable.tsum_prod,tsum_fintype]
  refine sum_congr rfl fun j _ => ?_
  rw [theta,← tsum_mul_left]
  exact tsum_congr fun q => period_term hn ht hu j q v

theorem theta_dual {B : ℝ} (hb : 0 < B) (y v : ℝ) :
    (√(B/π):ℂ) * (theta B y v:ℂ) = DualHeat.dual 0 0 0 y B v := by
  rw [← DualHeat.poisson 0 hb,DualHeat.weight,moment,theta,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_inj,mul_assoc]
  apply congrArg (fun z => √(B/π)*z)
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  simp only [Gaussian.atom,Gaussian.wave,zero_mul,pow_zero,one_mul,mul_one,← exp_add]
  congr 1
  ring

end
end HeatKernel.FirstFoot.Weyl
