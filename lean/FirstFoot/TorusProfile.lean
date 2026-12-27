/-
Fourier coefficients of the heat profile after multiplication by
the ordinary Weyl denominator. The omitted coordinate winds by an
integer when any cube variable is shifted by an integer.
-/
import FirstFoot.TorusFrequency
import FirstFoot.TorusSource

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Torus
noncomputable section

open MeasureTheory Weyl
open Gaussian Wronskians Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Turns (SU)

def profile (b : Fin n) (K : ℝ → SU n → ℝ) (s : ℝ) (x : Vec n) :=
  (K s (groupPoint b x):ℂ) * Weyl.delta (chart b x)

theorem chart_period (b : Fin n) (x : Vec n) (k : Fin n → ℤ) (i : Fin n) :
    zeta (chart b (integerMap n k + x) i) = zeta (chart b x i) := by
  rw [zeta_phase,zeta_phase,Turns.same_phase]
  refine ⟨k i - if i = b then ∑ j, k j else 0,?_⟩
  simp only [chart,Pi.add_apply,sum_add_distrib,integerMap,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,Int.cast_sub,apply_ite Int.cast,Int.cast_sum,Int.cast_zero]
  split <;> ring

theorem profile_periodic (b : Fin n) (K : ℝ → SU n → ℝ) (t : ℝ) :
    Periodic (profile b K t) := by
  intro k x
  have he : groupPoint b (integerMap n k + x) = groupPoint b x := by
    apply Subtype.ext
    change Turns.point (chart b (integerMap n k+x)) = Turns.point (chart b x)
    unfold Turns.point
    congr 1
    funext i
    simpa only [Function.comp_apply,zeta_phase] using chart_period b x k i
  rw [profile,profile,he,delta_phase (chart_period b x k)]

theorem moment_as_sum (b : Fin n) (K : ℝ → SU n → ℝ) (t : ℝ)
    (hc : Continuous (profile b K t)) (p : Fin n → ℤ) :
    momentOf b p (K t) = (∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ:ℤ):ℂ) *
        coefficient (relative b (p ∘ σ)) (profile b K t)) / (n.factorial:ℂ) := by
  have he (x : Vec n) : restrictClass b (K t) (chart b x) * Weyl.delta (chart b x) =
      profile b K t x := by
    have hg : groupPoint b (chart b x) = groupPoint b x := by
      apply Subtype.ext
      change Turns.point (chart b (chart b x)) = Turns.point (chart b x)
      rw [chart_fixed b (chart_sum b x)]
    rw [profile,restrictClass,hg]
  let A := fun (σ : Equiv.Perm (Fin n)) (x : Vec n) =>
    ((Equiv.Perm.sign σ:ℤ):ℂ) * (profile b K t x * conj (Weyl.wave (relative b (p ∘ σ)) x))
  have hi (σ : Equiv.Perm (Fin n)) (_ : σ ∈ univ) : Integrable (A σ) (cube n) :=
    cube_int (continuous_const.mul (hc.mul (continuous_star.comp (wave_cont _))))
  have ha (x : Vec n) : profile b K t x * conj (alternant p (chart b x)) = ∑ σ, A σ x := by
    rw [alternant_sum,map_sum,mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [map_mul,map_intCast,wave_chart,mul_left_comm]
  simp only [momentOf_clear,he,ha]
  rw [integral_finsetSum _ hi]
  simp only [A,integral_const_mul,coefficient]

end
end HeatKernel.FirstFoot.Torus
