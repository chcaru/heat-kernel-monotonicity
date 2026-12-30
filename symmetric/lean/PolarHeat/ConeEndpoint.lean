/-
Approximate identity at the face, proved by translation, homogeneity and dominated convergence.
-/
import PolarHeat.ConeScaling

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

theorem zoom {A : ℝ → V → ℝ} {S : Set V} (hf : Integrable f)
    (hs : IsCompact S) (ho : ∀ u x, x ∉ S → A u x = 0)
    (ha : ∀ᶠ u in 𝓝 (0:ℝ), ∀ x, ContinuousAt (Function.uncurry A) (u,x)) (y : V) :
    Tendsto (fun u => ∫ z, f z * A u (y + √u • z)) (𝓝 0)
      (𝓝 ((∫ z, f z) * A 0 y)) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ha
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℝ) δ).prod hs).exists_bound_of_continuousOn
    (f := Function.uncurry A) (fun z hz => (hd hz.1 z.2).continuousWithinAt)
  rw [← integral_mul_const]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖f z‖ * |M|) _ _ (hf.norm.mul_const _) (Eventually.of_forall ?_)
  · filter_upwards [ha] with u hu
    have hc : Continuous (A u) := continuous_iff_continuousAt.mpr fun x =>
      (hu x).comp (continuousAt_const.prodMk_nhds continuousAt_id)
    exact hf.aestronglyMeasurable.mul (hc.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds (0:ℝ) hδ] with u hu
    apply Eventually.of_forall
    intro z
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases hx : y + √u • z ∈ S
    · exact (hM (u,y + √u • z) ⟨hu,hx⟩).trans (le_abs_self _)
    simp [ho u _ hx]
  · intro z
    have hh : Tendsto (fun u : ℝ => (u,y + √u • z)) (𝓝 0) (𝓝 (0,y)) := by
      simpa using! (show Continuous (fun u : ℝ => (u,y + √u • z)) by fun_prop).tendsto 0
    exact tendsto_const_nhds.mul ((ha.self_of_nhds y).tendsto.comp hh)

namespace LocalData
variable (m : LocalData R G q d)

def start (t s : ℝ) :=
  mass R q (incident R q) * (m.χ (s • d) * m.a.U G t (s • d))

lemma I_start (ht : 0 < t) (s : ℝ) :
    Tendsto (fun u => m.I t u s) (𝓝[>] 0) (𝓝 (m.start t s)) := by
  have he : ∀ᶠ u in 𝓝 (0:ℝ), ∀ x, ContinuousAt (Function.uncurry (m.amplitude t s)) (u,x) := by
    filter_upwards [gt_mem_nhds ht] with u hu x
    have hk : ContinuousAt (fun p : ℝ × V => m.a.B d p.1 s p.2) (u,x) :=
      m.poly.continuous.continuousAt.comp
        (continuousAt_fst.prodMk_nhds (continuousAt_const.prodMk_nhds continuousAt_snd))
    have hc : Tendsto (fun p : ℝ × V => (t-p.1,p.2)) (𝓝 (u,x)) (𝓝 (t-u,x)) :=
      (continuousAt_const.sub continuousAt_fst).prodMk_nhds continuousAt_snd
    exact (hk.mul (m.cut.smooth.continuous.continuousAt.comp continuousAt_snd)).mul
      ((m.a.smooth m.flow (sub_pos.mpr hu) x).continuousAt.tendsto.comp hc)
  have ho (u : ℝ) (x : V) (hx : x ∉ tsupport m.χ) : m.amplitude t s u x = 0 := by
    simp [amplitude,image_eq_zero_of_notMem_tsupport hx]
  have hh := zoom (gauss_int R q (incident R q)) m.cut.compact ho he (s • d)
  have hv : m.amplitude t s 0 (s • d) = m.χ (s • d) * m.a.U G t (s • d) := by
    simp [amplitude,Gauge.B]
  rw [hv] at hh
  exact (hh.mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun _ hu => (m.I_eq hu t s).symm)
end LocalData
end
end PolarHeat.Stratum
