/-
The second moment of the even Gaussian with the through-wall weight as a continuous linear functional.
-/
import PolarHeat.ConeMass

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

abbrev density (R : ι → Factor V) (q : V) := gauss R q (thru R q)
abbrev μ0 (R : ι → Factor V) (q : V) := mass R q (thru R q)

lemma μ0_pos (h : StarFlow R G) (q : V) : 0 < μ0 R q :=
  mass_pos h q (fun _ hi => mem_inc.mpr (inc_zero (mem_thru.mp hi)))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma density_neg (R : ι → Factor V) (q x : V) : density R q (-x) = density R q x := by
  change D0 R q (-x) * bell (-x) = D0 R q x * bell x
  simp [D0_neg,bell]

lemma density_bound (R : ι → Factor V) (q : V) (hf : Continuous f)
    {C : ℝ} {n : ℕ} (h : ∀ x, ‖f x‖ ≤ C * (1+‖x‖)^n) :
    Integrable (fun x => density R q x * f x) := by
  refine ((gauss_moment R q (thru R q) n).const_mul C).mono'
    ((gauss_cont R q _).mul hf).aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  rw [norm_mul,Real.norm_of_nonneg (gauss_nonneg R q _ _),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h x) (gauss_nonneg ..)

lemma form_int (R : ι → Factor V) (q : V) (B : Form V) :
    Integrable (fun x => density R q x * B x x) := by
  apply density_bound R q ((B.continuous.clm_apply continuous_id))
    (C := ‖B‖) (n := 2)
  intro x
  refine ((B x).le_opNorm x).trans ((mul_le_mul_of_nonneg_right
    (B.le_opNorm x) (norm_nonneg _)).trans ?_)
  rw [mul_assoc,← sq]
  gcongr
  simp

set_option maxHeartbeats 800000 in
def moment2 (R : ι → Factor V) (q : V) : Form V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (E := Form V) (F' := ℝ) (𝕜 := ℝ) {
    toFun := fun (B : Form V) => ∫ z, density R q z * B z z
    map_add' := by
      intro B C
      simp only [add_apply,mul_add]
      exact integral_add (form_int ..) (form_int ..)
    map_smul' := by
      intro a B
      simp only [RingHom.id_apply,_root_.smul_apply,smul_eq_mul,mul_left_comm (density R q _)]
      rw [integral_const_mul]
  }

lemma moment2_eq (R : ι → Factor V) (q : V) (B : Form V) :
    moment2 R q B = ∫ z, density R q z * B z z := rfl
end
end PolarHeat.Stratum
