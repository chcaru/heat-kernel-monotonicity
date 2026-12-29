/-
Only the diagonal leading Gaussian and vanishing at fixed off-diagonal points enter the uniqueness test.
-/
import PolarHeat.RotateHeat
import PolarHeat.MetricTransfer
import PolarHeat.Image

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {L : Submodule ℤ V} {G H : ℝ → V → ℝ} {t a δ : ℝ}


/- Uniformity over compact sets by a finite cover. -/
omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
lemma compact_uniform {α : Type*} {l : Filter α} {P : α → V → Prop} {s : Set V}
    (hs : IsCompact s) (h : ∀ x ∈ s, ∀ᶠ p in l ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ t in l, ∀ x ∈ s, P t x := by
  refine hs.induction_on (p := fun s => ∀ᶠ t in l, ∀ x ∈ s, P t x)
    (by simp) (fun _ _ e ht => ht.mono fun _ hh x hx => hh x (e hx)) ?_ ?_
  · intro s t hs ht
    filter_upwards [hs,ht] with t h1 h2 x hx
    exact hx.elim (h1 x) (h2 x)
  intro x hx
  obtain ⟨p,hp,q,hq,hh⟩ := eventually_prod_iff.mp (h x hx)
  exact ⟨{y | q y}, mem_nhdsWithin_of_mem_nhds hq, hp.mono fun _ ht _ hy => hh ht hy⟩

lemma compact_cell {X : Type*} [MetricSpace X] [CompactSpace X] {M : LocalFlats X L}
    {b : X} {f : V → X} (hf : f ∈ M.charts b) : CellCompact L := by
  refine ⟨?_,fun x => ?_⟩
  · refine (isCompact_closedBall (0:V) (Metric.diam (Set.univ : Set X))).of_isClosed_subset
      (cell_closed _) ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,← (M.cell hf).mp hx]
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  obtain ⟨z,hz,-⟩ := M.nearest hf x
  exact ⟨z,hz⟩

structure PoleGerm (L : Submodule ℤ V) (G : ℝ → V → ℝ) : Prop where
  diagonal : ∃ S : ℝ → ℝ → ℝ, (∀ t, 0 < t → ∀ r, 0 < S t r) ∧
    Tendsto (fun p : ℝ × V => S p.1 ‖p.2‖ * G p.1 p.2)
      ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 0) (𝓝 1)
  away : ∀ x, InCell L x → x ≠ 0 → Tendsto (Function.uncurry G)
    ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 x) (𝓝 0)

variable {w : Mirror V}

omit [FiniteDimensional ℝ V] in
lemma PoleGerm.small (h : PoleGerm L G) (hw : w.Allowed L)
    (hc : CellCompact L) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, InCell L x →
      scaledDiff (1+a) (G t ∘ w.linear) (G t) x ≤ a := by
  apply compact_uniform hc.compact
  intro x hx
  have hm := (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝[>] 0) from tendsto_id).prodMap (w.linear.continuous.tendsto x)
  by_cases hn : x = 0
  · subst x
    obtain ⟨S,hS,hD⟩ := h.diagonal
    rw [map_zero] at hm
    have he := (hD.comp hm).sub (hD.const_mul (1+a))
    have hz : ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0:V), 0 < p.1 :=
      tendsto_fst.eventually self_mem_nhdsWithin
    filter_upwards [he.eventually (gt_mem_nhds (show 1 - (1+a)*1 < 0 by linarith)),hz] with p hp ht
    change S p.1 ‖w.linear p.2‖ * G p.1 (w.linear p.2) -
      (1+a) * (S p.1 ‖p.2‖ * G p.1 p.2) < 0 at hp
    rw [LinearIsometryEquiv.norm_map,mul_left_comm (1+a),← mul_sub] at hp
    exact (neg_of_mul_neg_right hp (hS _ ht _).le).le.trans ha.le
  have hn' : w.linear x ≠ 0 := fun e => hn (w.linear.injective (e.trans (map_zero _).symm))
  have he := ((h.away _ (hw.cell hx) hn').comp hm).sub ((h.away _ hx hn).const_mul (1+a))
  rw [mul_zero,sub_zero] at he
  exact (he.eventually (gt_mem_nhds ha)).mono fun _ h' => LE.le.trans (le_of_lt h') le_rfl
end
end PolarHeat.PDE
