/-
Compact local Riemannian covers have a uniform metric radius and uniform short lifting.
-/
import PolarHeat.SmoothCover
import PolarHeat.UniqueContinuation

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace LocalCover

open Set Metric
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : Y → X}
    [CompactSpace Y] (c : LocalCover p)
include c

theorem uniform : ∃ r > 0, LocalMetric p r := by
  choose d hd he using c.2.2
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun y : Y => isOpen_ball (x := y) (ε := d y))
    (fun y _ => mem_iUnion.mpr ⟨y,mem_ball_self (hd y)⟩)
  refine ⟨r,hr,fun a b hb => ?_⟩
  obtain ⟨y,hy⟩ := h a (mem_univ _)
  exact he y a (hy (mem_ball_self hr)) b (hy (mem_ball.mpr (by rwa [dist_comm])))

variable [CompactSpace X]

theorem uniform_lift {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, ∀ y x, dist (p y) x < d → ∃ z, p z = x ∧ dist y z < r := by
  let W := {a : Y × X | ∃ z, p z = a.2 ∧ dist a.1 z < r}
  have he : W = Prod.map id p '' {a : Y × Y | dist a.1 a.2 < r} := by
    ext ⟨y,x⟩
    constructor
    · rintro ⟨z,hz,hd⟩
      exact ⟨(y,z),hd,Prod.ext rfl hz⟩
    rintro ⟨⟨u,v⟩,h,k⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact ⟨v,rfl,h⟩
  have ho : IsOpen W := by
    rw [he]
    exact ((show IsOpenMap (id : Y → Y) from fun s hs => by simpa using hs).prodMap c.2.1.isLocalHomeomorph.isOpenMap) _
      (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const)
  rcases Wᶜ.eq_empty_or_nonempty with ht|ht
  · exact ⟨1,one_pos,fun y x _ => (notMem_compl_iff.mp
      (show (y,x) ∉ Wᶜ by rw [ht];simp))⟩
  have hf : Continuous (fun z : Y × X => dist (p z.1) z.2) :=
    (c.2.1.continuous.comp continuous_fst).dist continuous_snd
  obtain ⟨a,ha,hb⟩ := ho.isClosed_compl.isCompact.exists_isMinOn ht hf.continuousOn
  refine ⟨dist (p a.1) a.2,dist_pos.mpr (fun e => ha ⟨a.1,e,by rwa [dist_self]⟩),?_⟩
  intro y x hx
  exact notMem_compl_iff.mp (show (y,x) ∉ Wᶜ from fun h => hx.not_ge (hb h))

theorem covering (hx : Joined X) (hy : Joined Y) : Covering p := by
  obtain ⟨r,hr,he⟩ := c.uniform
  obtain ⟨d,hd,hl⟩ := c.uniform_lift hr
  refine ⟨c.1,hy,hx,min r d,lt_min hr hd,fun a b h => he a b (lt_min_iff.mp h).1,?_⟩
  intro a x h
  obtain ⟨b,hb,hs⟩ := hl _ _ (lt_min_iff.mp h).2
  exact ⟨b,hb,by rwa [← he _ _ hs,hb]⟩
end LocalCover
end
end PolarHeat.Riemann
