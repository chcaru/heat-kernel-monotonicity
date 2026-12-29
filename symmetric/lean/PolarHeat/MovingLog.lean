/-
Averaging commutes with the simultaneous small-time and moving-source limit at differentiability points.
-/
import PolarHeat.MovingTail
import PolarHeat.GlobalLower
import PolarHeat.LogDerivative

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X]

namespace Bridge

variable {σ : ℝ → ℝ} {c : ℝ → X}

/-- The velocity limit and the ordinary derivative of squared distance at
one endpoint. Sources may approach the specified source in any direction. -/
def JointLaw (K : ℝ → X → X → ℝ) (c : ℝ → X) (a : X) : Prop :=
  ∃ e, HasDerivAt (fun s => dist a (c s)^2) e 0 ∧
    Tendsto (fun z : ℝ × X => (4*z.1 * velocity K c z.1 z.2) / K z.1 z.2 (c 0))
      (𝓝[>] 0 ×ˢ 𝓝 a) (𝓝 (-e))

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma half_of_joint (h : ∀ b ∈ midpoints a (c 0), JointLaw K c b) :
    HalfDerivative K a c := by
  intro b hb
  obtain ⟨e,he,ht⟩ := h b hb
  have hs : Tendsto (fun z : ℝ × X => (z.1/2,z.2)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 b)
      (𝓝[>] (0:ℝ) ×ˢ 𝓝 b) := (half_time.comp tendsto_fst).prodMk tendsto_snd
  refine ⟨e,he,(ht.comp hs).congr' (Eventually.of_forall fun z => ?_)⟩
  dsimp only [Function.comp_apply]
  rw [show 4*(z.1/2) = 2*z.1 by ring]

lemma moving_log (hk : Bridge.Semigroup μ K c) (hu : Upper K c)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < σ t ∧ |σ t| ≤ 1) (hl : Lower K σ)
    (h : HalfDerivative K a c) {d : ℝ} (hd : HasDerivAt (fun s => dist a (c s)^2) d 0) :
    JointLaw K c a := by
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝 a
  let W (p : ℝ × X) := mass K σ p.2 (c 0) p.1
  let J (p : ℝ × X) := flux K σ p.2 c p.1
  have ht : Tendsto Prod.fst l (𝓝[>] 0) := tendsto_fst
  have hm (b : X) : LocalControl l W J (-(d/2)) b := by
    by_cases hb : b ∈ midpoints a (c 0)
    · obtain ⟨e,he,he'⟩ := h b hb
      rw [endpoint hb (hd.div_const 2) he] at he'
      left
      have hv : Tendsto (fun z : (ℝ × X) × X => (z.1.1,z.2)) (l ×ˢ 𝓝 b)
          (𝓝[>] 0 ×ˢ 𝓝 b) := (ht.comp tendsto_fst).prodMk tendsto_snd
      refine (he'.comp hv).congr' ?_
      filter_upwards [hv.eventually (tendsto_fst.eventually self_mem_nhdsWithin),
        hv.eventually (tendsto_fst.eventually hs)] with z hz hs'
      exact (hk.ratio hz hs'.1 z.1.2 z.2).symm
    exact Or.inr (hu.moving_tail hb (hs.mono fun _ h => h.2))
  obtain ⟨A,hA,ha⟩ := hl
  have hh : Tendsto (fun p => (∫ x, J p x ∂μ) / ∫ x, W p x ∂μ) l (𝓝 (-(d/2))) := by
    refine average ?_ ?_ ?_ hm hA ?_
    · filter_upwards [ht.eventually self_mem_nhdsWithin,ht.eventually hs] with p hp hs' y
      exact hk.mass_pos hp hs'.1 _ _ y
    · filter_upwards [ht.eventually self_mem_nhdsWithin] with p hp
      exact hk.mass_integrable hp _ _ _
    · filter_upwards [ht.eventually self_mem_nhdsWithin] with p hp
      exact hk.flux_integrable hp _ _
    · filter_upwards [ht.eventually self_mem_nhdsWithin,ht.eventually ha] with p hp hb
      unfold W
      rw [hk.integral_mass hp]
      exact hb _ _
  refine ⟨d,hd,?_⟩
  have hh' := hh.const_mul 2
  rw [show 2*(-(d/2)) = -d by ring] at hh'
  refine hh'.congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin,ht.eventually hs] with p hp hs'
  have hp' : 0 < scale σ (energy p.2 (c 0)) p.1 := mul_pos hs'.1 (exp_pos _)
  unfold W J
  rw [hk.integral_mass hp,hk.integral_flux hp,mul_div_mul_left _ _ hp'.ne']
  ring

end Bridge
end
end PolarHeat
