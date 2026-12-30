/-
Joint limits for spatial two-jets, with time tending to zero and position varying independently.
-/
import PolarHeat.InteriorHessian
import PolarHeat.LocalSecond

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace Spatial

structure Limit (x : V) (G : ℝ → V → ℝ) (g : V → ℝ) : Prop where
  regular : ∀ᶠ p in atStart x, ContDiffAt ℝ 2 (G p.1) p.2
  smooth : ContDiffAt ℝ 2 g x
  value : Tendsto (Function.uncurry G) (atStart x) (𝓝 (g x))
  first : ∀ v : V, Tendsto (fun p => fderiv ℝ (G p.1) p.2 v)
    (atStart x) (𝓝 (fderiv ℝ g x v))
  mixed : ∀ u v : V, Tendsto (fun p => second (G p.1) p.2 u v)
    (atStart x) (𝓝 (second g x u v))

lemma constant (hc : ContDiffAt ℝ 2 f x) : Limit x (fun _ => f) f := by
  have ht : Tendsto (fun p : ℝ × V => p.2) (atStart x) (𝓝 x) := tendsto_snd
  refine ⟨ht.eventually (hc.eventually (by decide)),hc,hc.continuousAt.tendsto.comp ht,?_,?_⟩
  · intro v
    exact ((hc.continuousAt_fderiv (by decide)).clm_apply continuousAt_const).tendsto.comp ht
  intro u v
  have hd := (hc.fderiv_right (m := 1) (by decide)).continuousAt_fderiv one_ne_zero
  exact ((hd.clm_apply continuousAt_const).clm_apply continuousAt_const).tendsto.comp ht

lemma time (x : V) : Limit x (fun t _ => t) (fun _ => 0) := by
  exact ⟨Eventually.of_forall fun _ => contDiffAt_const,contDiffAt_const,
    tendsto_fst.mono_right nhdsWithin_le_nhds,
    fun _ => by simp, fun _ _ => by simp [second]⟩

end Spatial
end
end PolarHeat.Riemann
