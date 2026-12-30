/-
Transfer the full first-derivative expansion from the contracted weighted integral to the face.
-/
import PolarHeat.FaceTimeIntegral
import PolarHeat.DifferentiatedTransfer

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

lemma step_initial (t s : ℝ) : m.step t 0 s = m.initial t s := by simp [step]

lemma initial_reg (ht : 0 < t) : ContDiff ℝ ∞ (m.initial t) := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ => s • d) := contDiff_id.smul contDiff_const
  exact (P_smooth R q d t).mul (contDiff_const.mul ((m.cut.smooth.comp hc).mul
    ((m.a.regular m.flow ht).comp hc)))

lemma step_deriv (hu : 0 < u) (ht : u < t) (s : ℝ) :
    HasDerivAt (fun v => m.step t v s) (m.rate t u s) u := by
  apply ((m.I_time hu ht s).const_mul (P R q d t s)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with v hv
  exact if_neg hv.ne'

lemma step_continuous {b : ℝ} (ht : 0 < t) (hb : b < t) (s : ℝ) :
    ContinuousOn (fun v => m.step t v s) (Set.Icc 0 b) := by
  intro v hv
  rcases hv.1.eq_or_lt with rfl|h
  · have hl : ContinuousWithinAt (fun v => m.step t v s) (Set.Ioi 0) 0 := by
      unfold ContinuousWithinAt
      dsimp only
      rw [m.step_initial]
      apply ((m.I_start ht s).const_mul (P R q d t s)).congr'
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (if_neg (ne_of_gt hv)).symm
    exact (continuousWithinAt_insert_self.mpr hl).mono fun y hy =>
      hy.1.eq_or_lt.elim (fun he => Or.inl he.symm) Or.inr
  exact (m.step_deriv h (hv.2.trans_lt hb) s).continuousAt.continuousWithinAt

theorem transfer :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Nonempty (Transfer m.initial (m.terminal ε)) := by
  filter_upwards [m.errors_small,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with ε he hp he'
  change 0 < ε at hp
  obtain ⟨M,hM,hm⟩ := he
  refine ⟨m.step,m.rate,(ε * ·),m.bound M,m.bound_pos hM,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨mul_pos hp ht,(mul_lt_of_lt_one_left ht he').le⟩
  filter_upwards [hm,atStart_pos] with p h ht
  have h₀ := mul_pos hp ht
  have h₁ := mul_lt_of_lt_one_left ht he'
  refine ⟨(m.initial_reg ht).contDiffAt.of_le (by decide),m.step_initial _ _,
    if_neg h₀.ne',m.step_continuous ht h₁ _,fun u hu => ?_⟩
  have hk := hu.2.trans h₁
  have hv := h u hu.1 hu.2.le
  have hd := m.rate_deriv hk p.2
  refine ⟨m.step_deriv hu.1 hk _,?_,hd.differentiableAt,?_⟩
  · rw [rate_eq]
    exact m.integrate_bound hu.1 hk _ _ (fun x => (hv x).1)
  rw [hd.deriv]
  exact m.integrate_bound hu.1 hk _ _ (fun x => (hv x).2)

theorem transfer_expansion :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p b, Expansion (m.terminal ε) p b → Expansion m.initial p b := by
  filter_upwards [m.transfer] with ε h p b
  exact h.some.expansion
end LocalData
end
end PolarHeat.Stratum
