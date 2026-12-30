/-
Cut down a remainder using one compact neighborhood in both the position and parameter.
-/
import PolarHeat.MovingTails
import PolarHeat.AverageBounds
import PolarHeat.ExtendSmooth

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

variable {A B T : ℝ → ℝ × V → ℝ} {H' F' : ℝ × V → ℝ} {χ : ℝ × V → ℝ} {δ : ℝ}

omit [MeasurableSpace V] [BorelSpace V] in
lemma joint_cut {P : ℝ → ℝ × V → Prop} (h : ∀ᶠ p in atStart (0 : ℝ × V), P p.1 p.2) :
    ∃ b : ContDiffBump (0:ℝ × V),
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ tsupport (b : ℝ × V → ℝ), P t z := by
  obtain ⟨pt,ht,px,hx,hp⟩ := eventually_prod_iff.mp h
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  let b : ContDiffBump (0:ℝ × V) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨b,ht.mono fun t h z hz => hp h (hs ?_)⟩
  rw [b.tsupport_eq] at hz
  exact hz

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma Tail.uniform (h : Tail T) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in atStart (0:ℝ × V),
    |T p.1 p.2| ≤ C ∧ |D clock (T p.1) p.2| ≤ C := by
  obtain ⟨_,⟨a,hv⟩,⟨b,hs⟩⟩ := h
  exact ⟨max (|a|+1) (|b|+1),by positivity,
    (hv.abs.eventually (ge_mem_nhds (lt_max_of_lt_left (lt_add_one _)))).and
    (hs.abs.eventually (ge_mem_nhds (lt_max_of_lt_right (lt_add_one _))))⟩

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma tail_cut_bound (h : Tail T) {C : ℝ} (hc : 0 < C)
    (hk : ContDiff ℝ ∞ χ) (hb : HasCompactSupport χ)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ tsupport χ,
      |T t z| ≤ C ∧ |D clock (T t) z| ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z,
      |χ z * T t z| ≤ M ∧ |D clock (fun y => χ y * T t y) z| ≤ M := by
  obtain ⟨a,ha⟩ := hb.exists_bound_of_continuous hk.continuous
  obtain ⟨b,hb'⟩ := (hb.fderiv_apply ℝ clock).exists_bound_of_continuous
    (smoothD hk clock).continuous
  refine ⟨(|a|+|b|+1)*C,by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t hs ht z
  by_cases hz : z ∈ tsupport χ
  · have hx := hs z hz
    have h₀ : |χ z| ≤ |a| := (ha z).trans (le_abs_self _)
    have h₁ : |D clock χ z| ≤ |b| := (hb' z).trans (le_abs_self _)
    rw [D,fderiv_fun_mul (hk.differentiable (by simp) z)
      ((h.reg t ht).differentiable one_ne_zero z),add_apply]
    simp only [_root_.smul_apply,smul_eq_mul,abs_mul]
    refine ⟨(mul_le_mul h₀ hx.1 (abs_nonneg _) (abs_nonneg _)).trans ?_,?_⟩
    · gcongr; linarith [abs_nonneg b]
    have h₂ := mul_le_mul h₀ hx.2 (abs_nonneg _) (abs_nonneg _)
    have h₃ := mul_le_mul hx.1 h₁ (abs_nonneg _) hc.le
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    unfold D at h₂ h₃
    nlinarith
  have hx : χ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  have ht' : (fun y => χ y * T t y) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hx] with x hx
    rw [hx,zero_mul]
  simp [D,ht'.fderiv_eq,show χ z = 0 from hx.eq_of_nhds]
  positivity
end
end PolarHeat.Stratum
