/-
Green identity with the one-sided weight via an almost everywhere derivative, no wall terms.
-/
import PolarHeat.CompactTranslation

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

def flux (R : ι → Factor V) (q : V) (f g : V → ℝ) (v x : V) :=
  W R q x * (f x * (second g x v v + incidentSlope R q x v * fderiv ℝ g x v) -
    g x * (second f x v v + incidentSlope R q x v * fderiv ℝ f x v))

lemma flux_zero (h : StarFlow R G) (q : V) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (v : V) :
    Integrable (flux R q f g v) ∧ (∫ x, flux R q f g v x) = 0 := by
  let A := fun x => f x * D v g x - g x * D v f x
  have ha : ContDiff ℝ ∞ A := (hf.mul (smoothD hg v)).sub (hg.mul (smoothD hf v))
  have hk : HasCompactSupport A :=
    hs.mul_right.sub (hs.fderiv_apply ℝ v).mul_left
  have hl : LocallyLipschitz (fun z => W R q z * A z) :=
    lip_mul (weight_lip R q _) ((ha.of_le (by decide : (1:WithTop ℕ∞) ≤ ∞)).locallyLipschitz)
  apply lip_integral hl hk.mul_left v
  filter_upwards [ae_free h.central q] with x hx
  have he := ((fixed_line (hf.differentiable (by simp) x) v).fun_mul
    (fixed_second (hg.of_le (by decide)) x v v)).fun_sub
    ((fixed_line (hg.differentiable (by simp) x) v).fun_mul
      (fixed_second (hf.of_le (by decide)) x v v))
  convert! (W_deriv h hx v).fun_mul he using 1
  simp only [zero_smul,add_zero,flux]
  ring

omit [MeasurableSpace V] [BorelSpace V] in
lemma trace_rational (R : ι → Factor V) (q : V) (f : V → ℝ) (x : V) :
    (∑ i, let v := stdOrthonormalBasis ℝ V i
          second f x v v + incidentSlope R q x v * fderiv ℝ f x v) =
      rationalOp R q f x := by
  let e := stdOrthonormalBasis ℝ V
  simp only [rationalOp,euclidean,sum_add_distrib]
  congr 1
  simp only [incidentSlope,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have he : ∑ i, ⟪(R j).a,e i⟫ * fderiv ℝ f x (e i) = fderiv ℝ f x (R j).a := by
    simp_rw [real_inner_comm _ (R j).a]
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (fderiv ℝ f x) (e.sum_repr' (R j).a)
  rw [← he,mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  dsimp only [e]
  ring

theorem cone_green (h : StarFlow R G) (q : V) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) :
    let φ := fun x => W R q x *
      (f x * rationalOp R q g x - g x * rationalOp R q f x)
    Integrable φ ∧ (∫ x, φ x) = 0 := by
  let e := stdOrthonormalBasis ℝ V
  let J := fun i => flux R q f g (e i)
  have he : (fun x => W R q x *
      (f x * rationalOp R q g x - g x * rationalOp R q f x)) =
      (fun x => ∑ i, J i x) := by
    funext x
    rw [← trace_rational,← trace_rational]
    simp only [mul_sum,← sum_sub_distrib,J,flux,e]
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (J i) := (flux_zero h q hf hs hg (e i)).1
  dsimp only
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_eq_zero fun i _ => (flux_zero h q hf hs hg (e i)).2
end
end PolarHeat.Stratum
