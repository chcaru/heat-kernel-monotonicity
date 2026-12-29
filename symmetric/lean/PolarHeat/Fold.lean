/-
Folding by linear optimization on a compact fiber. No enumeration
of the reflection group or regularity of a boundary stratum is needed.
The local statement treats corners and single walls at once.
-/
import PolarHeat.Image

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def region (F : Set (Mirror V)) : Set V := {x | ∀ w ∈ F, w.Holds x}

def InteriorPoint (F : Set (Mirror V)) (c : V) : Prop := ∀ w ∈ F, w.cut < ⟪w.n,c⟫

variable {L : Submodule ℤ V} {F : Set (Mirror V)} {x c : V}

omit [FiniteDimensional ℝ V] in
lemma region_closed (F : Set (Mirror V)) : IsClosed (region F) := by
  simp only [region, Mirror.Holds, Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.inner continuous_id)

omit [FiniteDimensional ℝ V] in
lemma Mirror.flip_dist (w : Mirror V) (x y : V) : dist (w.flip y) (w.flip x) = dist y x := by
  rw [flip, flip, dist_add_right, w.linear.isometry.dist_eq]

lemma fold_max {g : V → ℝ} (hg : Continuous g) (hc : InteriorPoint F c)
    (hf : F.Finite) (hx : x ∈ region F)
    (h : ∀ w ∈ F, ⟪w.n,x⟫ = w.cut → ∀ z, g (w.flip z) = g z)
    (hm : ∀ y ∈ region F, g y ≤ g x) : IsLocalMax g x := by
  have hn : ∀ᶠ y in 𝓝 x, ∀ w ∈ F, ¬ w.Holds y → ⟪w.n,x⟫ = w.cut := by
    rw [eventually_all_finite hf]
    intro w hw
    rcases (hx w hw).eq_or_lt with he | he
    · exact Eventually.of_forall fun _ _ => he.symm
    have he' : ∀ᶠ y in 𝓝 x, w.cut < ⟪w.n,y⟫ :=
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).mem_nhds he
    exact he'.mono fun _ hy hp => (hp hy.le).elim
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hn
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, ?_⟩
  intro y hy
  let B := Metric.closedBall x (dist y x) ∩ {z | g z = g y}
  have hb : IsCompact B := (isCompact_closedBall ..).inter_right
    (isClosed_eq hg continuous_const)
  obtain ⟨z, ⟨hz,hzy⟩, hmax⟩ := hb.exists_isMaxOn ⟨y, Metric.mem_closedBall.mpr le_rfl, rfl⟩
    (f := fun z => ⟪z,c-x⟫) (continuous_id.inner continuous_const).continuousOn
  have hr : z ∈ region F := by
    intro w hw
    by_contra hnot
    have ha := he ((Metric.mem_closedBall.mp hz).trans_lt hy) w hw hnot
    have hp : 0 < ⟪w.n,c-x⟫ := by rw [inner_sub_right, ha]; exact sub_pos.mpr (hc _ hw)
    have hmem : w.flip z ∈ B := by
      refine ⟨?_, (h w hw ha z).trans hzy⟩
      have hd := w.flip_dist x z
      rw [w.fixes x ha] at hd
      rw [Metric.mem_closedBall, hd]
      exact Metric.mem_closedBall.mp hz
    exact (w.flip_advance z hp hnot).not_ge (hmax hmem)
  exact (show g z = g y from hzy).symm.trans_le (hm _ hr)


omit [FiniteDimensional ℝ V] in
lemma cell_closed (L : Submodule ℤ V) : IsClosed {x | InCell L x} := by
  simp only [cell_iff, Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.mul (continuous_id.inner continuous_const)) continuous_const

omit [FiniteDimensional ℝ V] in
lemma Mirror.linear_mem {W : Submodule ℝ V} {w : Mirror V} (h : w.n ∈ W) (hx : x ∈ W) :
    w.linear x ∈ W := by
  rw [w.linear_eq]
  exact W.sub_mem hx (W.smul_mem _ h)

lemma fold_global [DiscreteTopology L] {s : ℝ} (hs : 0 < s)
    (hc : InteriorPoint F c) {W : Submodule ℝ V} (hw : ∀ w ∈ F, w.n ∈ W)
    (ha : ∀ w ∈ F, w.Allowed L) (hx : InCell L x) (hxw : x ∈ W) :
    ∃ y ∈ region F, y ∈ W ∧ ∀ t : ℝ, theta L s (t • y) = theta L s (t • x) := by
  let B := Metric.closedBall (0 : V) ‖x‖ ∩ (W : Set V) ∩ {y | InCell L y} ∩
    {y | ∀ t : ℝ, theta L s (t • y) = theta L s (t • x)}
  have hb : IsCompact B := by
    refine (((isCompact_closedBall ..).inter_right W.closed_of_finiteDimensional).inter_right
      (cell_closed L)).inter_right ?_
    rw [Set.setOf_forall]
    exact isClosed_iInter fun t => isClosed_eq
      ((theta_continuous L hs).comp (continuous_const.smul continuous_id)) continuous_const
  obtain ⟨y, ⟨⟨⟨hy,hyW⟩,hyL⟩,he⟩,hm⟩ := hb.exists_isMaxOn
    ⟨x, ⟨⟨by simp, hxw⟩, hx⟩, fun _ => rfl⟩
    (f := fun u => ⟪u,c⟫) (continuous_id.inner continuous_const).continuousOn
  refine ⟨y, ?_, hyW, he⟩
  intro w h
  by_contra hn
  have H := ha w h
  have hk : w.k = 0 := by_contra fun e => hn (H.outer hyL e)
  have hy' : w.flip y ∈ B := by
    rw [Mirror.flip, hk, zero_smul, add_zero]
    refine ⟨⟨⟨?_, Mirror.linear_mem (hw w h) hyW⟩, H.cell hyL⟩, fun t => ?_⟩
    · simpa using hy
    rw [← map_smul, H.theta_eq]
    exact he t
  have hp : 0 < ⟪w.n,c⟫ := by simpa [Mirror.cut, hk] using hc w h
  exact (w.flip_advance y hp hn).not_ge (hm hy')
end
end PolarHeat
