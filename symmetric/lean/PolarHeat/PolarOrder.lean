/-
Global folding and the strict ray criterion. The hypotheses on
heat regularity and approximation are separated from the algebraic
conditions on the density and the walls.
-/
import PolarHeat.SourceLimit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

lemma fold_ray {L : Submodule ℤ V} {g : V → ℝ} (hg : Continuous g)
    (hs : ∀ w ∈ F, w.k = 0 → ∀ x, g (w.linear x) = g x)
    (hc : InteriorPoint F c)
    (ha : ∀ w ∈ F, w.Allowed L) (hx : InCell L x) :
    ∃ y ∈ region F, ∀ t : ℝ, g (t • y) = g (t • x) := by
  let B := Metric.closedBall (0 : V) ‖x‖ ∩ {y | InCell L y} ∩
    {y | ∀ t : ℝ, g (t • y) = g (t • x)}
  have hb : IsCompact B := by
    refine ((isCompact_closedBall ..).inter_right
      (cell_closed L)).inter_right ?_
    rw [Set.setOf_forall]
    exact isClosed_iInter fun t => isClosed_eq
      (hg.comp (continuous_const.smul continuous_id)) continuous_const
  obtain ⟨y, ⟨⟨hy,hyL⟩,he⟩,hm⟩ := hb.exists_isMaxOn
    ⟨x, ⟨by simp, hx⟩, fun _ => rfl⟩
    (f := fun u => ⟪u,c⟫) (continuous_id.inner continuous_const).continuousOn
  refine ⟨y, ?_, he⟩
  intro w h
  by_contra hn
  have H := ha w h
  have hk : w.k = 0 := by_contra fun e => hn (H.outer hyL e)
  have hy' : w.flip y ∈ B := by
    rw [Mirror.flip, hk, zero_smul, add_zero]
    refine ⟨⟨?_, H.cell hyL⟩, fun t => ?_⟩
    · simpa using hy
    rw [← map_smul, hs w h hk]
    exact he t
  have hp : 0 < ⟪w.n,c⟫ := by simpa [Mirror.cut, hk] using hc w h
  exact (w.flip_advance y hp hn).not_ge (hm hy')


variable {K : Field V} {P : Set V} {L : Submodule ℤ V}

lemma Approximation.reflect (h : Approximation F R K) {t : ℝ} (ht : 0 < t) :
    Symmetric F K t := by
  obtain ⟨u,-,hs,-,hl⟩ := h.exists_sequence
  intro w hw y
  exact tendsto_nhds_unique_of_eventuallyEq (hl _ ht _) (hl _ ht _)
    (Eventually.of_forall fun n => hs n _ ht w hw y)

theorem Approximation.radial (h : Approximation F R K) (A : Admissible F P R)
    (hz : (0 : V) ∈ region F) (hi : region F ⊆ P)
    (ha : ∀ v ∈ P, ∀ w ∈ P, 0 ≤ ⟪v,w⟫) (hw : ∀ w ∈ F, w.Allowed L)
    {t : ℝ} (ht : 0 < t) (hK : Continuous fun y => K (t,y)) :
    Radial L (fun y => K (t,y)) := by
  intro x hx
  obtain ⟨c,hc⟩ := A.interior
  have hs (w) (h' : w ∈ F) (hk : w.k = 0) (x) : K (t,w.linear x) = K (t,x) := by
    simpa only [Mirror.flip, hk, zero_smul, add_zero] using h.reflect ht w h' x
  obtain ⟨y,hy,he⟩ := fold_ray hK hs hc hw hx
  simpa only [he] using h.order A hz hi ha ht hy

omit [FiniteDimensional ℝ V] in
lemma strict_radial {f : V → ℝ} (hm : Radial L f)
    (ha : ∀ x, AnalyticOnNhd ℝ (fun a : ℝ => f (a • x)) Set.univ)
    (hp : ∀ x ∉ L, f x < f 0) : StrictRadial L f := by
  intro x hx hn
  have he : x ∉ L := by
    intro e
    have hl := hx.2 x e
    simp [hn] at hl
  exact strict_from_peak (ha x) (hm _ hx) (by simpa using hp _ he)

theorem Approximation.strict (h : Approximation F R K) (A : Admissible F P R)
    (hz : (0 : V) ∈ region F) (hi : region F ⊆ P)
    (ha : ∀ v ∈ P, ∀ w ∈ P, 0 ≤ ⟪v,w⟫) (hw : ∀ w ∈ F, w.Allowed L)
    {t : ℝ} (ht : 0 < t) (hK : Continuous fun y => K (t,y))
    (he : ∀ x, AnalyticOnNhd ℝ (fun a : ℝ => K (t,a • x)) Set.univ)
    (hp : ∀ x ∉ L, K (t,x) < K (t,0)) : StrictRadial L (fun y => K (t,y)) :=
  strict_radial (h.radial A hz hi ha hw ht hK) he hp
end
end PolarHeat.PDE
