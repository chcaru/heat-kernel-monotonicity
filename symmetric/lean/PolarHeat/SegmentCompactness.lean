/-
Nearly minimizing paths converge pointwise along a filter to a constant-speed minimizing segment.
-/
import PolarHeat.LocalFlats
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact

open Filter
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Join

variable {X : Type} [MetricSpace X] {a b : X} {ε : ℝ}

structure Approx (a b : X) (ε : ℝ) (γ : ℝ → X) : Prop where
  start : γ 0 = a
  finish : γ 1 = b
  speed : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
    dist (γ s) (γ t) ≤ |s-t| * dist a b + ε

lemma hit (γ : ℝ → X) (ha : γ 0 = a) (hb : γ 1 = b) (hc : ContinuousOn γ (Set.Icc (0:ℝ) 1)) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ τ 1 = 1 ∧ ∀ s ∈ Set.Icc (0:ℝ) 1,
      τ s ∈ Set.Icc (0:ℝ) 1 ∧ dist a (γ (τ s)) = s * dist a b := by
  have h (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ∃ t ∈ Set.Icc (0:ℝ) 1, dist a (γ t) = s * dist a b := by
    refine intermediate_value_Icc zero_le_one (f := fun t => dist a (γ t))
      (((continuous_const (y := a)).dist continuous_id).comp_continuousOn hc) ?_
    rw [ha,hb,dist_self]
    exact ⟨mul_nonneg hs.1 dist_nonneg,mul_le_of_le_one_left dist_nonneg hs.2⟩
  choose! f hf using h
  refine ⟨fun s => if s = 0 then 0 else if s = 1 then 1 else f s,by simp,by simp,?_⟩
  intro s hs
  dsimp only
  split_ifs with h0 h1
  · simp [ha,h0]
  · simp [hb,h1]
  exact hf s hs

lemma limit (u : ℝ → ℝ → X) {γ : ℝ → X} (hγ : MapClusterPt γ (𝓝[>] 0) u)
    (hu : ∀ ε, 0 < ε → Approx a b ε (u ε)) : Approx a b 0 γ := by
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), Approx a b ε (u ε) :=
    eventually_mem_nhdsWithin.mono fun ε hε => hu ε hε
  refine ⟨?_,?_,?_⟩
  · by_contra hn
    obtain ⟨ε,hε,h⟩ := ((hγ.frequently ((continuous_apply (A := fun _ : ℝ => X) 0).continuousAt
      |>.eventually_ne hn)).and_eventually ht).exists
    exact hε h.start
  · by_contra hn
    obtain ⟨ε,hε,h⟩ := ((hγ.frequently ((continuous_apply (A := fun _ : ℝ => X) 1).continuousAt
      |>.eventually_ne hn)).and_eventually ht).exists
    exact hε h.finish
  intro s hs t ht'
  by_contra! h
  let r := (dist (γ s) (γ t) + |s-t| * dist a b) / 2
  have hl : ∀ᶠ f in 𝓝 γ, r < dist (f s) (f t) :=
    ((continuous_apply s).dist (continuous_apply t)).continuousAt.eventually
      (lt_mem_nhds (by dsimp [r]; linarith))
  have hr : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < r - |s-t| * dist a b :=
    (eventually_lt_nhds (by dsimp [r]; linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,he,hf,hg⟩ := ((hγ.frequently hl).and_eventually (ht.and hr)).exists
  linarith [hf.speed s hs t ht']

lemma exact_segment {γ : ℝ → X} (h : Approx a b 0 γ) : Segment γ := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hst (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (he : s ≤ t) : dist (γ s) (γ t) = |s-t| * dist a b := by
    apply le_antisymm (by simpa only [add_zero] using h.speed s hs t ht)
    have l := h.speed 0 h0 s hs
    have r := h.speed t ht 1 h1
    have d := dist_triangle (γ 0) (γ s) (γ 1)
    have d' := dist_triangle (γ s) (γ t) (γ 1)
    rw [h.start,h.finish] at d
    rw [h.start,abs_of_nonpos (sub_nonpos.mpr hs.1)] at l
    rw [h.finish,abs_of_nonpos (sub_nonpos.mpr ht.2)] at r
    rw [h.finish] at d'
    rw [abs_of_nonpos (sub_nonpos.mpr he)]
    linarith
  intro s hs t ht
  rw [h.start,h.finish]
  rcases le_total s t with he|he
  · exact hst s t hs ht he
  rw [dist_comm,abs_sub_comm]
  exact hst t s ht hs he

theorem compactness [CompactSpace X] (h : ∀ ε, 0 < ε → ∃ γ : ℝ → X, Approx a b ε γ) :
    ∃ γ, Segment γ ∧ γ 0 = a ∧ γ 1 = b := by
  classical
  haveI : Nonempty X := ⟨a⟩
  choose! u hu using h
  obtain ⟨γ,_,hγ⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map u (𝓝[>] (0:ℝ))) (by simp)
  have he := limit u hγ hu
  exact ⟨γ,exact_segment he,he.start,he.finish⟩

end Join

end
end PolarHeat.Riemann
