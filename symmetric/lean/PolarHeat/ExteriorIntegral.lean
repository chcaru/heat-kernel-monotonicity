/-
The entire exterior integral is a C¹ second-order error with both coefficients zero.
-/
import PolarHeat.ExteriorBounds
import PolarHeat.FaceRemainders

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

variable {ε r : ℝ} (j : InteriorAt R ((1-ε) • q) G)

variable {b : ℝ × V → ℝ}

def exterior (ε : ℝ) (b : ℝ × V → ℝ) (t s : ℝ) :=
  ∫ x, W R q x * m.farField ε b t s x

lemma exterior_regular (hl : ε < 1) (ht : 0 < t) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ 1 (m.exterior ε b t) ∧ ∀ s, deriv (m.exterior ε b t) s =
      ∫ x, W R q x * part (m.farField ε b t) s x := by
  have hk := m.rem_reg hl ht hb
  have hd (s : ℝ) := (compact_param (A := m.farField ε b t) (t := s)
    (weight_lip R q (incident R q)).continuous m.cut.compact (m.rem_zero ε b t)
    (Eventually.of_forall fun _ _ => hk.contDiffAt.of_le (by decide))).2.2
  refine ⟨?_,fun s => (hd s).deriv⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hd s).differentiableAt,?_⟩
  have hp : Function.uncurry (part (m.farField ε b t)) =
      D clock (Function.uncurry (m.farField ε b t)) := by
    ext p
    exact (part_deriv (A := m.farField ε b t) (t := p.1) (x := p.2)
      (hk.contDiffAt.of_le (by decide))).2
  have hn (s : ℝ) (x : V) (hx : x ∉ tsupport m.χ) : part (m.farField ε b t) s x = 0 := by
    rw [part,show (fun r => m.farField ε b t r x) = fun _ => 0 from funext fun _ =>
      m.rem_zero _ _ _ _ _ hx]
    simp
  have he : deriv (m.exterior ε b t) = fun s =>
      ∫ x, W R q x * part (m.farField ε b t) s x := funext fun s => (hd s).deriv
  rw [he]
  refine continuous_iff_continuousAt.mpr fun s =>
    (compact_param (t := s) (weight_lip R q (incident R q)).continuous m.cut.compact hn
      (Eventually.of_forall fun r x => ?_)).2.2.continuousAt
  rw [hp]
  exact (smoothD hk clock).contDiffAt.of_le (by decide)

lemma indicator_bound {C : ℝ} (hc : 0 < C) (t : ℝ)
    (h : ∀ x, |f x| ≤ (tsupport m.χ).indicator (fun _ => C*t^2) x) :
    |∫ x, f x| ≤ (volume.real (tsupport m.χ)+1)*C*t^2 := by
  have hS := m.cut.compact.isCompact
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg _) ((integrableOn_const hS.measure_lt_top.ne
      (C := C*t^2)).integrable_indicator hS.measurableSet)
    (Eventually.of_forall h)).trans ?_)
  rw [integral_indicator_const _ hS.measurableSet,smul_eq_mul,mul_assoc]
  gcongr
  simp

theorem exterior_expansion (he : 0 < ε) (hl : ε < 1) (b : ContDiffBump (0:ℝ × V)) :
    Expansion (m.exterior ε b) (fun _ => 0) (fun _ => 0) := by
  obtain ⟨C,hC,h⟩ := m.far_estimate he hl b
  have hv : 0 ≤ volume.real (tsupport m.χ) := ENNReal.toReal_nonneg
  refine ⟨contDiffAt_const,contDiffAt_const,(volume.real (tsupport m.χ)+1)*C,by positivity,?_⟩
  filter_upwards [atStart_pos,h] with z ht hh
  obtain ⟨hk,hd⟩ := m.exterior_regular hl ht b.contDiff
  rw [hd,deriv_const,mul_zero,sub_zero,sub_zero,sub_zero,sub_zero]
  exact ⟨hk.contDiffAt,m.indicator_bound hC _ (fun x => (hh x).1),
    m.indicator_bound hC _ (fun x => (hh x).2)⟩
end LocalData
end
end PolarHeat.Stratum
