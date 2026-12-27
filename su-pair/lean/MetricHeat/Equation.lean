/-
A classical fundamental solution, with spatial regularity and the
equation both expressed in local coordinates. The weak point source
uses Haar probability. Positivity and invariance are conclusions of
the construction, with no assumptions of either in the definition.
-/
import MetricHeat.Laplacian
import MatrixHeat

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open MatrixHeat MeasureTheory
variable {d : ℕ} {B : Fin d → Mat n}

structure Kernel (hn : 0 < n) (h : Axes B) (a : SU n) (K : ℝ → SU n → ℝ) : Prop where
  spatial : ∀ t, 0 < t → h.Regular (K t)
  joint : ContinuousOn (Function.uncurry K) (Set.Ioi 0 ×ˢ Set.univ)
  operator : ContinuousOn (fun p : ℝ × SU n => h.beltrami (K p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ)
  equation : ∀ t, 0 < t → ∀ g, HasDerivAt (fun s => K s g) (h.beltrami (K t) g) t
  source : ∀ f : SU n → ℝ, Continuous f →
    Tendsto (fun t => ∫ g, K t g * f g ∂haar hn) (𝓝[>] 0) (𝓝 (f a))

variable {K : ℝ → SU n → ℝ} {a : SU n} {h : Axes B} {hn : 0 < n}
    {ι : Type} [Fintype ι] {Y : ι → Mat n} {hY : Frame Y}

theorem Kernel.in_frame (hk : Kernel hn h a K) (hY : Frame Y) : From hn hY a K := by
  refine ⟨⟨fun t ht => (h.regular_iff hn _).mp (hk.spatial _ ht),hk.joint,?_,?_⟩,hk.source⟩
  · exact hk.operator.congr fun p hp => (h.all_frames hn (hk.spatial _ hp.1) hY _).symm
  intro t ht g
  rw [← h.all_frames hn (hk.spatial _ ht) hY]
  exact hk.equation _ ht g

theorem in_coordinates (hk : From hn hY a K) (h : Axes B) : Kernel hn h a K := by
  have hr : ∀ t, 0 < t → h.Regular (K t) :=
    fun t ht => (h.regular_iff hn _).mpr (hk.regular _ ht)
  refine ⟨hr,hk.joint,?_,?_,hk.source⟩
  · exact hk.operator.congr fun p hp => h.all_frames hn (hr _ hp.1) hY _
  intro t ht g
  rw [h.all_frames hn (hr _ ht) hY]
  exact hk.heat _ ht g

theorem kernel_iff (hn : 0 < n) (h : Axes B) (hY : Frame Y) (a : SU n) (K : ℝ → SU n → ℝ) :
    Kernel hn h a K ↔ From hn hY a K :=
  ⟨fun hk => hk.in_frame hY,fun hk => in_coordinates hk h⟩

theorem intrinsic_heat (hn : 0 < n) (h : Axes B) (a : SU n) :
    Kernel hn h a (fun t => heat t a) :=
  in_coordinates (heat_from hn h.toFrame a) h

theorem Kernel.unique (hk : Kernel hn h a K) {t : ℝ} (ht : 0 < t) :
    K t = heat t a :=
  (hk.in_frame h.toFrame).unique ht

theorem Kernel.independent (hk : Kernel hn h a K)
    {e : ℕ} {C : Fin e → Mat n} (hC : Axes C) : Kernel hn hC a K :=
  in_coordinates (hk.in_frame h.toFrame) hC

theorem intrinsic_rise (hn : 4 ≤ n) {H : ℝ → SU n → SU n → ℝ}
    (hk : ∀ a, Kernel (by omega : 0 < n) h a (fun t => H t a))
    {t : ℝ} (ht : 0 < t) : Rise (H t) :=
  MatrixHeat.obstruction hn ht fun a => (hk a).in_frame h.toFrame

end
end HeatKernel.FirstFoot.MetricHeat
