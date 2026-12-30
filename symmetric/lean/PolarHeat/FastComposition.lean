/-
Pull Gaussian derivative bounds back by any fixed smooth map.
-/
import PolarHeat.AllJetDecay
import PolarHeat.AbsorbConstant
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type}
    {U P Q : Set E} {D : Y → E → ℝ} {K : ℝ → Y → E → F}
    {t δ M : ℝ}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {V : Set G}
    {n : ℕ}

theorem Fast.comp (k : Fast U D K) (ho : IsOpen U) (hv : IsOpen V)
    {p : G → E} (hp : ContDiffOn ℝ ∞ p V) (hs : Set.MapsTo p V U) :
    Fast V (fun y => D y ∘ p) (fun t y => K t y ∘ p) := by
  refine ⟨fun t ht y => (k.smooth t ht y).comp hp hs,?_⟩
  intro n P hP hS δ hd
  obtain ⟨B,hB,hb⟩ := jet_bound hp hv n hP hS
  have hQ := hP.image_of_continuousOn (hp.continuousOn.mono hS)
  have hu : p '' P ⊆ U := Set.image_subset_iff.mpr (hS.trans hs)
  filter_upwards [self_mem_nhdsWithin,k.finite ho n hQ hu (half_pos hd),
    fixed hd (n.factorial * B^n)] with t ht hk hc y x hx
  have hj : 0 < t := ht
  rw [←iteratedFDerivWithin_of_isOpen _ hv (hS hx)]
  refine (norm_iteratedFDerivWithin_comp_le (k.smooth _ hj y) hp
    (WithTop.coe_le_coe.mpr le_top) ho.uniqueDiffOn hv.uniqueDiffOn hs (hS hx)
    (hk y _ (Set.mem_image_of_mem p hx)) (D := B) ?_).trans ?_
  · intro i hi hi'
    exact (hb i hi' x hx).trans (le_self_pow₀ hB (by omega))
  rw [mul_right_comm]
  exact hc _
end Stencil
end
end PolarHeat.Geometry
