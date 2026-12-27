/-
The only harmonic functions on the connected compact group are
constant. Use the energy identity, full support, frame reconstruction
and explicit exponential paths. No eigenvalue classification is needed.
-/
import MatrixHeat.Green
import MatrixHeat.Adjoint

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem log_exists (g : SU n) : ∃ X : Mat n, Tangent X ∧ NormedSpace.exp X = g.val := by
  obtain ⟨v,hv,U,he⟩ := coordinates g.property
  refine ⟨turn U (generator v),turn_tangent U ⟨skew _,traceless.mpr hv⟩,?_⟩
  change NormedSpace.exp ((U : Mat n) * generator v * star (U : Mat n)) = g.val
  rw [Turns.exp_conj,← he,mul_assoc,U.property.2,mul_one]

variable {F : Mat n → ℂ}

theorem harmonic_diff (hn : 0 < n) (b : Fin n) (hf : ContDiff ℝ 2 F)
    (hz : ∀ g : SU n, laplace b F g.val = 0) (g : SU n) (X : Mat n) (hx : Tangent X) :
    diff F X g.val = 0 := by
  let Q := fun (i : Directions n) (y : SU n) => ‖diff F (canonical n i) y.val‖^2
  have hc (i) : Continuous (Q i) :=
    ((diff_cont hf _).comp continuous_subtype_val).norm.pow 2
  have he : (∑ i, ∫ y, Q i y ∂haar hn) = 0 := by
    have h := energy hn b hf
    simp only [hz,zero_mul,integral_zero,eq_neg_iff_add_eq_zero,zero_add,Complex.ofReal_eq_zero] at h
    exact h
  have ha (i) : 0 ≤ Q i := fun _ => sq_nonneg _
  have hm (i) : diff F (canonical n i) g.val = 0 := by
    have hi : (∫ y, Q i y ∂haar hn) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => integral_nonneg (μ := haar hn) (ha j))).mp he
        i (mem_univ _)
    have hq := (integral_eq_zero_iff_of_nonneg (ha i) (haar_integrable hn (hc i))).mp hi
    have hu := congrFun (((hc i).ae_eq_iff_eq (haar hn) continuous_zero).mp hq) g
    simpa [Q] using hu
  rw [← (canonical_frame b).reconstruct X hx]
  simp only [diff,mul_sum,mul_smul_comm,map_sum,map_smul]
  exact sum_eq_zero fun i _ => by rw [show fderiv ℝ F g.val (g.val * canonical n i) = 0 from hm i,
    smul_zero]

theorem harmonic_constant (hn : 0 < n) (b : Fin n) (hf : ContDiff ℝ 2 F)
    (hz : ∀ g : SU n, laplace b F g.val = 0) (g : SU n) : F g.val = F 1 := by
  obtain ⟨X,hx,he⟩ := log_exists g
  let f := fun r => F (ray X hx.path r).val
  have hd (s) : HasDerivAt f 0 s := by
    rw [← harmonic_diff hn b hf hz (ray X hx.path s) X hx]
    exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt s (velocity X _ s)
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 1 0
  simpa [f,ray,he] using h

end
end HeatKernel.FirstFoot.MatrixHeat
