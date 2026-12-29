/-
The physical Fourier expansion of a full lattice, including concentration off all period translates.
-/
import PolarHeat.FlatIntrinsic
import PolarHeat.SpectralMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.FlatLaw
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic Module MeasureTheory

variable [FiniteDimensional ℝ V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) {L : Submodule ℤ V} {x y v : V} {t : ℝ}


def emptyRoots : Empty → Factor V := Empty.elim

def expansion : Spectrum V (ι → ℤ) where
  rate := eig b
  freq n := (2*π) • frequency b n
  coeff _ := 1
  energy n := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),eig]
    exact le_of_eq (by ring)
  finite := eig_finite b
  trace t ht := by simpa using spectral_sum b ht

lemma physical (ht : 0 < t) : (expansion b).profile t = spectral b t := by
  ext x
  rw [Spectrum.value _ ht,HeatSeries.value,spectral]
  apply tsum_congr
  intro i
  simp only [Spectrum.series,Spectrum.mode,expansion,one_mul,real_inner_smul_left,angle]
  rw [mul_comm,Complex.exp_ofReal_mul_I_re]

variable [MeasurableSpace V] [BorelSpace V]

lemma as_theta (ht : 0 < t) :
    (expansion b).profile t = fun x => scale b t * flatKernel (periods b) t x := by
  rw [physical b ht,funext (fun x => show flatKernel (periods b) t x =
    poissFactor b (4*t)⁻¹ * spectral b t x from congrFun (poisson_physical b ht) x)]
  ext x
  exact (inv_mul_cancel_left₀ (poissFactor_pos b (by positivity)).ne' _).symm

lemma expansion_pos (ht : 0 < t) (x : V) : 0 < (expansion b).profile t x := by
  rw [as_theta b ht]
  exact mul_pos (scale_pos b ht) (theta_positive _ (by positivity) _)

lemma concentrates : Concentrates (periods b) (expansion b).profile := by
  intro x hx
  obtain ⟨z,hz⟩ := exists_nearest (periods b) x
  let d := ‖x-z‖/2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hx (e.symm ▸ hz.1))))
  have hs : Tendsto (fun y : ℝ × V => y.1^2) ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 x) (𝓝 0) := by
    simpa using! ((tendsto_fst.mono_right nhdsWithin_le_nhds :
      Tendsto Prod.fst ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 x) (𝓝 0)).pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with y hy
    exact (expansion_pos b hy _).le
  filter_upwards [tendsto_fst.eventually (missing b (pow_pos hd 2)),
    tendsto_fst.eventually self_mem_nhdsWithin,tendsto_snd.eventually (Metric.ball_mem_nhds x hd)]
      with y hm hy he
  change 0 < y.1 at hy
  rw [Function.uncurry,as_theta b hy]
  refine hm y.2 _ (gaussian_sum _ _ (by positivity)) ?_
  intro w
  refine Or.inr ⟨rfl,pow_le_pow_left₀ hd.le ?_ _⟩
  rw [dist_comm,dist_eq_norm] at he
  have hn := norm_sub_le_norm_sub_add_norm_sub x y.2 (w:V)
  unfold d at *
  linarith [hz.2 _ w.property]
end
end PolarHeat.FlatLaw
