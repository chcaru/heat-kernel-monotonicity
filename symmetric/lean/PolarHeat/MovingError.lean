/-
Uniform pointwise estimates relative to the main integrand and a compact support indicator.
-/
import PolarHeat.MovingBounds
import PolarHeat.IntegratedRates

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

namespace LocalData
variable (m : LocalData R G q d)

def mainTerm (t u s : ℝ) (x : V) := P R q d t s * (W R q x * m.integrand t s u x)

def fluxTerm (t u s : ℝ) (x : V) := P R q d t s * (W R q x * m.noise t u s x)

def slopeTerm (t u s : ℝ) (x : V) :=
  P R q d t s / t * (⟪q+s • d,d⟫/2) * (W R q x * m.noise t u s x) +
    P R q d t s * (W R q x * part (m.noise t u) s x)

def errorBound (M t u s : ℝ) (x : V) :=
  6*M^2*t*(m.mainTerm t u s x + (tsupport m.χ).indicator (fun _ => (1:ℝ)) x)

lemma mainTerm_eq (t u s : ℝ) (x : V) :
    m.mainTerm t u s x = m.base t u s x * m.a.B d u s x * m.χ x := by
  unfold mainTerm base integrand test Gauge.kernel
  ring

lemma fluxTerm_eq (t u s : ℝ) (x : V) :
    m.fluxTerm t u s x = m.base t u s x * m.err u s x := by
  unfold fluxTerm base noise
  ring

lemma slopeTerm_eq (t u s : ℝ) (x : V) :
    m.slopeTerm t u s x =
      (⟪q+s • d,d⟫/2)/t * m.fluxTerm t u s x +
      ((⟪x-s • d,d⟫/2)/u * m.fluxTerm t u s x + m.base t u s x * part (m.err u) s x) := by
  rw [slopeTerm,m.noise_part]
  unfold fluxTerm base noise
  ring

lemma errors {M : ℝ} (hm : 1 ≤ M) (hu : 0 < u) (ht : u < t) (ht' : t ≤ 1) (s : ℝ) (x : V)
    (hb : x ∈ tsupport m.χ → m.Bounds M u s x)
    (ha : x ∈ tsupport m.χ → (∃ r : ℝ, m.χ =ᶠ[𝓝 x] fun _ => r) ∨ m.base t u s x ≤ u^3) :
    |m.fluxTerm t u s x| ≤ m.errorBound M t u s x ∧
    |m.slopeTerm t u s x| ≤ m.errorBound M t u s x := by
  rw [slopeTerm_eq,fluxTerm_eq,errorBound,mainTerm_eq]
  by_cases hx : x ∈ tsupport m.χ
  · rw [Set.indicator_of_mem hx]
    have hh := hb hx
    have h := m.base_nonneg hu ht s x
    have hv := m.cut.nonneg x
    have hp : 0 ≤ m.a.B d u s x := by linarith [hh.poly]
    refine rate_error hu ht.le ht' hm (by positivity) ?_ ?_ hh.pole hh.shift
    · rw [err]
      exact bound_error hu hm h hh.poly hv hh.rest hh.ann
        ((ha hx).imp_left fun ⟨_,hr⟩ => m.ann_local hr u s)
    rw [part_err]
    exact bound_error hu hm h hh.poly hv hh.restS hh.annS
      ((ha hx).imp_left fun ⟨_,hr⟩ => m.annS_local hr u s)
  have he : m.χ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  simp [Set.indicator_of_notMem hx,m.err_out hx,part_err,m.annS_local he,
    show m.χ x = 0 from he.eq_of_nhds]

theorem errors_small :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ p in atStart (0:ℝ),
    ∀ u, 0 < u → u ≤ ε*p.1 → ∀ x, |m.fluxTerm p.1 u p.2 x| ≤ m.errorBound M p.1 u p.2 x ∧
      |m.slopeTerm p.1 u p.2 x| ≤ m.errorBound M p.1 u p.2 x := by
  obtain ⟨M,hm,hM⟩ := m.budget
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m.cut.near.eventuallyEq_nhds
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), ‖s • d‖ < δ/2 :=
    (show Continuous (fun s : ℝ => ‖s • d‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hδ))
  filter_upwards [m.away_gain (half_pos hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with ε he hε
  refine ⟨M,hm,?_⟩
  filter_upwards [hM,he,atStart_pos,tendsto_snd.eventually hs,
    tendsto_fst.eventually (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))]
    with p hb hh ht hs ht' u hu hk x
  have hut : u < p.1 := hk.trans_lt (mul_lt_of_lt_one_left ht hε)
  refine m.errors hm hu hut ht' p.2 x (hb u hu hut.le x) (fun hx => ?_)
  by_cases ha : δ/2 ≤ ‖x-p.2 • d‖
  · exact Or.inr (hh u hu hk x hx ha)
  refine Or.inl ⟨1,hd ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  linarith [norm_le_norm_sub_add x (p.2 • d)]
end LocalData
end
end PolarHeat.Stratum
