/-
Classical heat solutions at positive time and their initial distributions.
-/
import SpinCover.SpinGreen

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

def productForm : Space n →L[ℝ] Space n →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ pairing 1 (fun f h => by rw [Real.norm_eq_abs,one_mul]; exact pair_bound f h)

theorem tendsto_pair {ι : Type*} {l : Filter ι} {u v : ι → Space n}
    (hu : Tendsto u l (𝓝 f)) (hv : Tendsto v l (𝓝 h)) :
    Tendsto (fun i => pairing (u i) (v i)) l (𝓝 (pairing f h)) :=
  (productForm.continuous₂.tendsto (f,h)).comp (hu.prodMk_nhds hv)

theorem uniform_at (h : ∀ g, ContinuousAt (fun p : ℝ × GroupEl n => u p.1 p.2) (t,g)) :
    ContinuousAt u t := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let V := fun p : ℝ × GroupEl n => ‖u p.1 p.2 - u t p.2‖ < ε
  have hp : ∀ᶠ p in (𝓝 t) ×ˢ 𝓝ˢ (Set.univ : Set (GroupEl n)), V p := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall ?_
    intro g _
    rw [← nhds_prod_eq]
    have hd := ((h g).sub (((u t).continuous.comp continuous_snd).continuousAt)).norm
    exact hd.eventually (gt_mem_nhds (by simpa using he))
  refine hp.curry.mono fun s hs => ?_
  rw [dist_eq_norm,ContinuousMap.norm_lt_iff _ he]
  exact fun g => hs.self_of_nhdsSet g (Set.mem_univ _)

structure Solution (a : Frame n) (u : ℝ → Space n) : Prop where
  regular : ∀ t, 0 < t → Twice (u t)
  joint : ∀ t, 0 < t → ∀ g, ContinuousAt (fun p : ℝ × GroupEl n => u p.1 p.2) (t,g)
  operator : ∀ t, 0 < t → ∀ g, ContinuousAt (fun p : ℝ × GroupEl n => a.lap (u p.1) p.2) (t,g)
  time : ∀ t, 0 < t → ∀ g, HasDerivAt (fun s => u s g) (a.lap (u t) g) t

def Starts (u : ℝ → Space n) (F : Space n → ℝ) :=
  ∀ h, Tendsto (fun t => pairing (u t) h) (𝓝[>] 0) (𝓝 (F h))

theorem Flow.solution (p : Flow a m u) : Solution a u :=
  ⟨fun t _ => tower_twice (p.mem t),fun _ _ _ => p.joint.continuousAt,
    fun _ _ _ => ((p.lap_cont.comp continuous_fst).eval continuous_snd).continuousAt,
    fun t _ => p.time t⟩

theorem Flow.starts (p : Flow a m u) : Starts u (pairing (u 0)) :=
  fun _ => tendsto_pair ((p.cont.tendsto 0).mono_left nhdsWithin_le_nhds) tendsto_const_nhds

theorem Solution.cont (p : Solution a u) (ht : 0 < t) : ContinuousAt u t :=
  uniform_at (p.joint t ht)
end
end HeatKernel.Spin
