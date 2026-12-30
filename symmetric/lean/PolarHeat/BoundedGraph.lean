/-
Convergence on the domain of a bounded closed linear relation, without assuming it is defined on the entire space.
-/
import PolarHeat.UniformParameter

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : F → G → Prop} {C : ℝ} {f : E → F} {g : E → G} {x : E} {s : Set E}
    {u v : F} {y z : G}

/-- A closed linear relation with a uniform bound on the second component.
Only closure along right limits is needed. -/
structure BoundedGraph (R : F → G → Prop) (C : ℝ) : Prop where
  pos : 0 < C
  sub : ∀ {u v y z}, R u y → R v z → R (u-v) (y-z)
  scale : ∀ {u y}, R u y → ∀ r : ℝ, R (r • u) (r • y)
  bound : ∀ {u y}, R u y → ‖y‖ ≤ C * ‖u‖
  closed : ∀ {a : ℝ → F} {b : ℝ → G} {u y},
    (∀ᶠ r in 𝓝[>] (0:ℝ), R (a r) (b r)) →
    Tendsto a (𝓝[>] (0:ℝ)) (𝓝 u) → Tendsto b (𝓝[>] (0:ℝ)) (𝓝 y) → R u y

namespace BoundedGraph
variable (h : BoundedGraph R C)
include h

lemma distance (hu : R u y) (hv : R v z) : dist y z ≤ C * dist u v := by
  rw [dist_eq_norm,dist_eq_norm]
  exact h.bound (h.sub hu hv)

lemma unique (hu : R u y) (hv : R u z) : y = z := by
  have hh := h.distance hu hv
  simpa using hh

lemma add (hu : R u y) (hv : R v z) : R (u+v) (y+z) := by
  simpa using h.sub hu (h.scale hv (-1))

theorem passes [CompleteSpace G] {a : ℝ → F} {b : ℝ → G}
    (hr : ∀ᶠ r in 𝓝[>] (0:ℝ), R (a r) (b r)) (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 u)) :
    ∃ y, R u y := by
  have hc : Cauchy (map b (𝓝[>] (0:ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance,fun ε he => ?_⟩
    have hq : Cauchy (map a (𝓝[>] (0:ℝ))) := (cauchy_nhds (a := u)).mono ha
    obtain ⟨T,hT,ht⟩ := (Metric.cauchy_iff.mp hq).2 (ε/C) (div_pos he h.pos)
    let D := {r | R (a r) (b r)} ∩ a ⁻¹' T
    have hd : D ∈ 𝓝[>] (0:ℝ) := inter_mem hr hT
    refine ⟨b '' D,image_mem_map hd,?_⟩
    rintro _ ⟨r,hr',rfl⟩ _ ⟨t,ht',rfl⟩
    exact (h.distance hr'.1 ht'.1).trans_lt ((lt_div_iff₀' h.pos).mp (ht _ hr'.2 _ ht'.2))
  obtain ⟨y,hy⟩ := cauchy_iff_exists_le_nhds.mp hc
  exact ⟨y,h.closed hr ha hy⟩
end BoundedGraph
end
end PolarHeat.Geometry
