/-
Trivialize coverings of spheres of dimension at least two using stereographic charts.
-/
import PolarHeat.SectionGluing
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

open Filter Topology Set Function Metric Module
open scoped Topology

namespace PolarHeat.PolarQuotient
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem punctured_chart (e : OpenPartialHomeomorph X E) (ht : e.target = univ)
    (hd : 1 < finrank ℝ E) {x : X} (hx : x ∈ e.source) :
    IsConnected (e.source ∩ {x}ᶜ) := by
  have he : e.source ∩ {x}ᶜ = e.symm '' {e x}ᶜ := by
    ext a
    constructor
    · rintro ⟨ha,hn⟩
      exact ⟨e a,fun h => hn (e.injOn ha hx h),e.left_inv ha⟩
    rintro ⟨z,hz,rfl⟩
    have hm : z ∈ e.target := ht.symm ▸ mem_univ _
    refine ⟨e.map_target hm,fun (h : e.symm z = x) => hz ?_⟩
    exact (e.right_inv hm).symm.trans (congrArg e h)
  rw [he]
  exact (isPathConnected_compl_singleton_of_one_lt_rank
    (one_lt_rank_of_one_lt_finrank hd) (e x)).isConnected.image _
    (e.continuousOn_symm.mono (by rw [ht]; exact subset_univ _))

lemma pole_section (u : sphere (0:E) 1) {p : Y → sphere (0:E) 1} (hp : IsCoveringMap p)
    {y : Y} (hy : p y ≠ u) : SectionOn {u}ᶜ p y := by
  have hu : ‖(u:E)‖ = 1 := by simp
  have hs : (stereographic hu).source = {u}ᶜ := stereographic_source hu
  rw [← hs]
  exact chart_section _ (stereographic_target hu) hp (hs.symm ▸ hy)

theorem sphere_sections [FiniteDimensional ℝ E] (hd : 2 < finrank ℝ E) :
    Sections (sphere (0:E) 1) := by
  intro Y _ p hp y
  let u := -(p y)
  have hy : p y ≠ u := ne_neg_of_mem_sphere ℝ one_ne_zero (p y)
  have hu : ‖(u:E)‖ = 1 := by simp
  have hs : (stereographic hu).source = {u}ᶜ := stereographic_source hu
  have he := (ℝ ∙ (u:E)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (show (u:E) ≠ 0 by intro hz; simp [hz] at hu)] at he
  refine glue_section (V := {p y}ᶜ) isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl
    ?_ ?_ hp hy (pole_section _ hp hy) (fun z hz => pole_section _ hp hz)
  · intro x
    by_cases hx : x = u
    · exact Or.inr (show x ≠ p y by rw [hx]; exact hy.symm)
    exact Or.inl hx
  rw [← hs]
  exact punctured_chart _ (stereographic_target hu) (by omega) (by rw [hs]; exact hy)
end
end PolarHeat.PolarQuotient
