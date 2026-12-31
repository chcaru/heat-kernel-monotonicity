/-
Polynomial bounds on jets are preserved by precomposition with a fixed smooth map.
-/
import PolarHeat.FiniteJetGrowth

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

theorem Growth.comp (k : Growth U K) (ho : IsOpen U) (hv : IsOpen V)
    {p : G → E} (hp : ContDiffOn ℝ ∞ p V) (hs : Set.MapsTo p V U) :
    Growth V (fun t y => K t y ∘ p) := by
  refine ⟨fun t ht y => (k.smooth t ht y).comp hp hs,?_⟩
  intro n P hP hS
  obtain ⟨B,hB,hb⟩ := jet_bound hp hv n hP hS
  have hQ := hP.image_of_continuousOn (hp.continuousOn.mono hS)
  have hu : p '' P ⊆ U := Set.image_subset_iff.mpr (hS.trans hs)
  obtain ⟨m,C,hC,hk⟩ := k.finite ho n hQ hu
  have hp' : 0 < B := lt_of_lt_of_le one_pos hB
  refine ⟨m,(n.factorial:ℝ) * C * B^n,by positivity,?_⟩
  intro t ht y x hx
  rw [← iteratedFDerivWithin_of_isOpen _ hv (hS hx),← le_div_iff₀' (pow_pos ht.1 _)]
  refine (norm_iteratedFDerivWithin_comp_le (k.smooth t ht.1 y) hp
    (WithTop.coe_le_coe.mpr le_top) ho.uniqueDiffOn hv.uniqueDiffOn hs (hS hx)
    (hk t ht y _ (Set.mem_image_of_mem p hx)) (D:=B) ?_).trans_eq ?_
  · intro i hi hi'
    exact (hb i hi' x hx).trans (le_self_pow₀ hB (by omega))
  ring

end Stencil
end
end PolarHeat.Geometry
