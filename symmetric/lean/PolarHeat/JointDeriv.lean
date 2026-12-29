/-
Obtain a derivative at one endpoint from locally Cauchy positive-time velocities and pointwise values.
-/
import PolarHeat.PairVelocity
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

namespace Bridge
variable {v : V} {F : X → X → ℝ}


/-- A uniform Cauchy bound in time, near one point, gives a joint
limit when every positive-time slice is continuous there. -/
lemma joint_cauchy {Y : Type} [TopologicalSpace Y] {y : Y} {g : ℝ → Y → ℝ}
    (hc : ∀ t, 0 < t → ContinuousAt (g t) y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ > (0:ℝ), ∀ᶠ z in 𝓝 y, ∀ t ∈ Set.Ioo 0 δ,
      ∀ u ∈ Set.Ioo 0 δ, |g t z - g u z| < ε) :
    ∃ e, Tendsto (fun p : ℝ × Y => g p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 e) := by
  apply CompleteSpace.complete
  rw [cauchy_map_iff]
  refine ⟨inferInstance,Metric.uniformity_basis_dist.tendsto_right_iff.mpr fun ε he => ?_⟩
  obtain ⟨δ,hδ,hz⟩ := h (ε/4) (by positivity)
  let t := δ/2
  have ht : t ∈ Set.Ioo 0 δ := ⟨half_pos hδ,half_lt_self hδ⟩
  have hh : ∀ᶠ p : ℝ × Y in 𝓝[>] 0 ×ˢ 𝓝 y, dist (g p.1 p.2) (g t y) < ε/2 := by
    filter_upwards [tendsto_fst.eventually (Ioo_mem_nhdsGT hδ),
      tendsto_snd.eventually hz,tendsto_snd.eventually
        (Metric.tendsto_nhds.mp (hc _ ht.1).tendsto (ε/4) (by positivity))] with p hp h₁ h₂
    have h₃ : dist (g p.1 p.2) (g t p.2) < ε/4 := by rw [Real.dist_eq]; exact h₁ _ hp _ ht
    exact (dist_triangle _ (g t p.2) _).trans_lt (by linarith)
  filter_upwards [tendsto_fst.eventually hh,tendsto_snd.eventually hh] with p hp hq
  exact (dist_triangle_right _ _ (g t y)).trans_lt (by linarith)

lemma joint_deriv {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ → X → ℝ} {u : ℝ → ℝ} {d : ℝ}
    (hd : ∀ t, 0 < t → ∀ s, HasDerivAt (f t) (g t s a) s)
    (hv : ∀ᶠ s in 𝓝 (0:ℝ), Tendsto (fun t => f t s) (𝓝[>] 0) (𝓝 (u s)))
    (h : Tendsto (fun p : ℝ × ℝ × X => g p.1 p.2.1 p.2.2)
      (𝓝[>] 0 ×ˢ 𝓝 (0,a)) (𝓝 d)) :
    HasDerivAt u d 0 ∧
      Tendsto (fun p : ℝ × X => g p.1 0 p.2) (𝓝[>] 0 ×ˢ 𝓝 a) (𝓝 d) := by
  refine ⟨?_,h.comp (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd))⟩
  have hg : Tendsto (fun p : ℝ × ℝ => g p.1 p.2 a) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 d) :=
    h.comp (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f' := fun t s => g t s a) (g' := fun _ => d)
    (Metric.tendstoUniformlyOnFilter_iff.mpr fun ε he => ?_) ?_ hv
  · filter_upwards [Metric.tendsto_nhds.mp hg ε he] with p hp
    rwa [dist_comm]
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp
  exact hd p.1 hp p.2

end Bridge
end
end PolarHeat
