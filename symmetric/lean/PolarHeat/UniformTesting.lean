/-
Uniform convergence of tests follows from joint convergence at every point of the compact space.
-/
import PolarHeat.PositiveLaws

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X : Type} [MetricSpace X] {d t : ℝ} {x y : X}

variable [CompactSpace X] {l : StrongDual ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable {J : Type*} {q : Filter J} {ε : J → ℝ} {u v : J → X} {p : J → C(X,ℝ)}

theorem all_points {P : J → X → Prop}
    (h : ∀ x, ∀ᶠ z : J × X in q ×ˢ 𝓝 x, P z.1 z.2) : ∀ᶠ j in q, ∀ x, P j x := by
  have h₁ : ∀ᶠ z : J × X in q ×ˢ 𝓝ˢ (Set.univ : Set X), P z.1 z.2 :=
    isCompact_univ.mem_prod_nhdsSet_of_forall (fun x _ => h x)
  exact h₁.curry.mono fun _ h x => h.self_of_nhdsSet x (Set.mem_univ x)

theorem testing (hf : ∀ x, Tendsto (fun z : J × X => p z.1 z.2) (q ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto p q (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have he : ∀ᶠ i in q, ∀ x, dist (p i x) (f x) < δ := by
    apply all_points
    intro x
    have hh := (hf x).dist (f.continuous.continuousAt.tendsto.comp tendsto_snd)
    rw [dist_self] at hh
    exact hh.eventually (gt_mem_nhds hd)
  filter_upwards [he] with i hi
  rw [dist_eq_norm]
  exact ((p i-f).norm_lt_iff hd).mpr fun x => by simpa [dist_eq_norm] using hi x

end
end PolarHeat.Riemann.Diffusion
