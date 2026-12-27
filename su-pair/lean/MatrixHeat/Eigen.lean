/-
Eigenvalue formula in the negative-trace metric. First work on the
torus with a cleared denominator and extend across all coincidences.
A change of orthonormal frame removes the diagonal assumption.
-/
import MatrixHeat.Radial
import MatrixHeat.Evaluation

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Torus Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem chi_real_smooth (hn : 0 < n) (m : Fin n → ℤ) : ContDiff ℝ 2 (chi hn m) :=
  by
    rw [contDiff_iff_contDiffAt]
    intro M
    simpa using contDiffAt_infty.mp (((chi_smooth hn m).restrict_scalars ℝ).contDiffAt (x := M)) 2

theorem alt_eigen (b : Fin n) (m : Fin n → ℤ) (x : Vec n) :
    radial (fun y => alternant m (chart b y)) x =
      -(casimir m:ℂ) * alternant m (chart b x) := by
  have he : (fun y => alternant m (chart b y)) =
      planes (fun p : Equiv.Perm (Fin n) => relative b (m ∘ p))
        (fun p => ((Equiv.Perm.sign p:ℤ):ℂ)) := by
    funext y
    simp only [alternant_sum,wave_chart,planes]
  rw [he,planes_radial]
  simp only [casimir_relative,casimir_permute,alternant_sum,wave_chart,mul_sum]

theorem chi_eigen_point (hn : 0 < n) (b : Fin n) (m : Fin n → ℤ)
    (hu : ∑ i, u i = 0) :
    laplace b (chi hn m) (point u) = -(casimir m:ℂ) * chi hn m (point u) := by
  have hs := chi_real_smooth hn m
  have hc : Cyclic (chi hn m) := chi_mul hn m
  have hp : (fun y => angular b (chi hn m) y * den b y) =
      (fun y => alternant m (chart b y)) := funext fun y => chi_clear hn m (chart_sum b y)
  refine diagonal_extension hn ((laplace_cont b hs).comp point_cont)
    (continuous_const.mul (hs.continuous.comp point_cont)) ?_ hu
  intro v hv
  have he := hc.radial hs b v
  rw [hp,alt_eigen,den,chart_fixed b hv] at he
  simp only [Function.comp_apply,Pi.mul_apply,mul_assoc,chi_clear hn m hv,he]

theorem chi_eigen (hn : 0 < n) (b : Fin n) (m : Fin n → ℤ) (g : SU n) :
    laplace b (chi hn m) g.val = -(casimir m:ℂ) * chi hn m g.val := by
  have hc : Cyclic (chi hn m) := chi_mul hn m
  obtain ⟨v,hs,U,hu⟩ := coordinates g.property
  have he : g.val = turn U (point v) := by
    change g.val = (U:Mat n)*point v*star (U:Mat n)
    rw [← hu,mul_assoc,U.property.2,mul_one]
  rw [he,hc.laplace (chi_real_smooth hn m),hc.invariant,chi_eigen_point hn b m hs]

end
end HeatKernel.FirstFoot.MatrixHeat
