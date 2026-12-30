/-
Differentiate the one-sided weighted integral, cancel the rational terms and differentiate the resulting error.
-/
import PolarHeat.MovingIntegrand
import PolarHeat.ConeGreen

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

namespace LocalData
variable (m : LocalData R G q d)

def I (t u s : ℝ) := ∫ x, W R q x * m.integrand t s u x

def J (t u s : ℝ) := ∫ x, W R q x * m.noise t u s x

lemma I_regular (hu : 0 < u) (ht : u < t) (s : ℝ) :
    Integrable (fun x => W R q x * m.integrand t s u x) ∧
    Integrable (fun x => W R q x * part (m.integrand t s) u x) ∧
    HasDerivAt (fun v => m.I t v s)
      (∫ x, W R q x * part (m.integrand t s) u x) u := by
  refine compact_param (weight_lip R q _).continuous m.cut.compact (fun v _ hx => m.off t s v hx) ?_
  filter_upwards [lt_mem_nhds hu,gt_mem_nhds ht] with r hr h' x
  exact (m.joint hr h' s x).of_le (by decide)

theorem I_time (hu : 0 < u) (ht : u < t) (s : ℝ) :
    HasDerivAt (fun v => m.I t v s) (m.J t u s) u := by
  obtain ⟨_,hi,hd⟩ := m.I_regular hu ht s
  obtain ⟨hk,hz⟩ := cone_green m.flow q (m.test_reg u s)
    m.cut.compact.mul_left (m.a.regular m.flow (sub_pos.mpr ht))
  convert! hd using 1
  rw [← add_zero (∫ x, W R q x * part (m.integrand t s) u x),← hz,← integral_add hi hk]
  apply integral_congr_ae
  filter_upwards [ae_free m.flow.central q] with x hx
  rw [m.split_time hu ht s hx,mul_add]

omit [MeasurableSpace V] [BorelSpace V] in
lemma noise_reg (ht : u < t) :
    ContDiff ℝ ∞ (fun p : ℝ × V => m.noise t u p.1 p.2) :=
  (((pulse_smooth _ _).comp
    (contDiff_snd.sub (contDiff_fst.smul contDiff_const))).mul (m.err_reg u)).mul
    ((m.a.regular m.flow (sub_pos.mpr ht)).comp contDiff_snd)

lemma J_param (ht : u < t) (s : ℝ) :
    Integrable (fun x => W R q x * m.noise t u s x) ∧
    Integrable (fun x => W R q x * part (m.noise t u) s x) ∧
    HasDerivAt (m.J t u) (∫ x, W R q x * part (m.noise t u) s x) s := by
  apply compact_param (weight_lip R q _).continuous m.cut.compact
  · intro r x hx
    simp [noise,m.err_out hx]
  exact Eventually.of_forall fun r x => (m.noise_reg ht).contDiffAt.of_le (by decide)

omit [MeasurableSpace V] [BorelSpace V] in
lemma noise_part (t u : ℝ) (s : ℝ) (x : V) :
    part (m.noise t u) s x =
      (Y R q d u s x / u * (⟪x-s • d,d⟫/2) * m.err u s x +
        Y R q d u s x * part (m.err u) s x) * m.a.U G (t-u) x := by
  have hd := part_deriv (A := m.err u) (t := s) (x := x)
    ((m.err_reg u).contDiffAt.of_le (by decide))
  exact (((Y_base R q d u s x).fun_mul hd.1).mul_const _).deriv
end LocalData
end
end PolarHeat.Stratum
