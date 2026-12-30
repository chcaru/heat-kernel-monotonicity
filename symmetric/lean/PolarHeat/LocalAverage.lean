/-
First two integrated coefficients of a local expansion, independent of the auxiliary cutoff.
-/
import PolarHeat.ConvolvedTail
import PolarHeat.LocalSeries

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

lemma trace2_local (R : ι → Factor V) (q : V) (he : F =ᶠ[𝓝 (0:ℝ × V)] H) :
    trace2 R q F =ᶠ[𝓝 0] trace2 R q H := by
  obtain ⟨S,hS,Y,hY,hs⟩ := mem_prod_iff.mp (show
      {z | F z = H z} ∈ 𝓝 (0:ℝ) ×ˢ 𝓝 (0:V) from by rw [← nhds_prod_eq]; exact he)
  filter_upwards [hS] with s hh
  have hv : slice F s =ᶠ[𝓝 0] slice H s := by
    filter_upwards [hY] with z hz
    exact hs (a := (s,z)) ⟨hh,hz⟩
  rw [trace2,trace2,hess,hess,(hv.fderiv (𝕜 := ℝ)).fderiv_eq]

theorem Series.integrate (R : ι → Factor V) (q : V) (hd : 0 < δ) (h : Series A F H) :
    ∃ b : ContDiffBump (0:ℝ × V),
    Expansion (localized R q δ b A) (fun s => μ0 R q * F (s,0))
      (fun s => δ/2 * trace2 R q F s + μ0 R q * H (s,0)) := by
  obtain ⟨hf,hh,T,ht,he⟩ := h
  obtain ⟨C,hC,ha⟩ := ht.uniform
  obtain ⟨b,hb⟩ := joint_cut (P := fun t z => A t z = F z + t * H z + t^2 * T t z ∧
    |T t z| ≤ C ∧ |D clock (T t) z| ≤ C) (he.and ha)
  have hk : ContDiff ℝ ∞ (b : ℝ × V → ℝ) := b.contDiff
  have hv := b.hasCompactSupport
  have h₁ := convolution_expansion R q (hk.mul hf) hv.mul_right hd
  have h₂ := convolution_expansion R q (hk.mul hh) hv.mul_right hd
  have h₃ := convolve_tail R q δ ht hk hv hC (hb.mono fun _ h x hx => (h x hx).2)
  have hm : (fun z => b z * F z) =ᶠ[𝓝 (0:ℝ × V)] F :=
    b.eventuallyEq_one.mono fun z hz => by simp [show b z = 1 from hz]
  have hn : ∀ᶠ s in 𝓝 (0:ℝ), b (s,0) = 1 :=
    (show Tendsto (fun s : ℝ => (s,(0:V))) (𝓝 0) (𝓝 0) from
      tendsto_id.prodMk_nhds tendsto_const_nhds).eventually b.eventuallyEq_one
  refine ⟨b,((h₁.add h₂.time).add h₃).congr ?_ ?_ ?_⟩
  · filter_upwards [tendsto_fst.eventually hb,atStart_pos] with z hb hz
    exact localized_eq R q δ hf hh hk hv (ht.reg _ hz) (fun x hx => (hb x hx).1) _
  · filter_upwards [hn] with s hs
    simp [hs]
  filter_upwards [hn,trace2_local R q hm] with s hs ht
  simp [hs,ht]
end
end PolarHeat.Stratum
