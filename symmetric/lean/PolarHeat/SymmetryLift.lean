/-
Symmetries intertwine across metric covers. Prove constancy of a
choice of lift in a connected family by local injectivity.
-/
import PolarHeat.Symmetry

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    {a b : A} {x y : X} {f : A → X} {r : ℝ}


lemma Joined.connected (h : Joined A) : PreconnectedSpace A := by
  constructor
  apply isPreconnected_of_forall_pair
  intro x _ y _
  obtain ⟨g,hg,hx,hy⟩ := h x y
  have hc : ContinuousOn g (Set.Icc (0:ℝ) 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨dist x y,dist_nonneg⟩) ?_).continuousOn
    intro a ha b hb
    rw [hg _ ha _ hb,hx,hy,Real.dist_eq,mul_comm]
    exact le_rfl
  exact ⟨g '' Set.Icc (0:ℝ) 1,Set.subset_univ _,⟨0,by simp,hx⟩,⟨1,by simp,hy⟩,isPreconnected_Icc.image _ hc⟩

namespace Covering
variable (p : Covering f)
include p

theorem respects (S : Symmetries A) (T : Symmetries X) (a b : A) :
    f (S.flip a b) = T.flip (f a) (f b) := by
  obtain ⟨r,hr,hl,_⟩ := p.charts
  let d := min S.r (min r T.r)/2
  have hS := S.positive
  have hT := T.positive
  have hd : 0 < d := by unfold d;positivity
  have hs : 2*d ≤ S.r := by unfold d;linarith [min_le_left S.r (min r T.r)]
  have hl' : 2*d ≤ min r T.r := by unfold d;linarith [min_le_right S.r (min r T.r)]
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hl'
  suffices f ∘ S.flip a = T.flip (f a) ∘ f from congrFun this b
  apply LocalMetric.unique p.upstairs hd (T.unique.shrink (show d ≤ T.r by linarith)) _ _ a
  · intro c hc
    simp only [Function.comp_apply]
    symm
    apply T.reverse
    · rw [hl _ _ (show dist a c < r by linarith)];linarith
    · rw [hl _ _ (show dist a c < r by linarith),hl _ _
        (show dist a (S.flip a c) < r by rw [S.distance];linarith),S.distance]
    have he := S.opposite a c (by linarith)
    rw [hl _ _ (show dist a c < r by linarith),
      hl _ _ (show dist c (S.flip a c) < r by linarith),he]
  · intro x y he
    rw [Function.comp_apply,Function.comp_apply,
      hl _ _ (by rw [(S.isometry _).dist_eq];linarith),(S.isometry _).dist_eq]
  intro x y he
  rw [Function.comp_apply,Function.comp_apply,(T.isometry _).dist_eq,hl x y (by linarith)]

theorem agree {B : Type*} [TopologicalSpace B] [PreconnectedSpace B] {g h : B → A}
    (hg : Continuous g) (hh : Continuous h) (h0 : ∃ x, g x = h x)
    (he : ∀ x, f (g x) = f (h x)) : g = h := by
  obtain ⟨r,hr,hl,-⟩ := p.charts
  have ha : IsClopen {x | g x = h x} := by
    refine ⟨isClosed_eq hg hh,?_⟩
    have ht : {x | g x = h x} = {x | dist (g x) (h x) < r} := by
      ext x
      constructor
      · intro hx; change g x = h x at hx; simp [hx,hr]
      intro hx
      exact dist_eq_zero.mp ((hl _ _ hx).symm.trans (dist_eq_zero.mpr (he _)))
    rw [ht]
    exact isOpen_lt (hg.dist hh) continuous_const
  funext x
  exact (show x ∈ {y | g y = h y} by rw [ha.eq_univ h0];trivial)


theorem commute (S : Symmetries A) (T : Symmetries X)
    {D : A → A} (hc : Continuous D) (hd : ∀ x, f (D x) = f x) (o m a : A) :
    D (S.flip m (S.flip o a)) = S.flip m (S.flip o (D a)) := by
  haveI : PreconnectedSpace A := p.upstairs.connected
  refine congrFun (p.agree (hc.comp (S.varies (S.flip o a))) (S.varies (S.flip o (D a)))
    ⟨o,?_⟩ ?_) m
  · simp only [Function.comp_apply,S.involution p.upstairs o _]
  intro x
  simp only [Function.comp_apply,hd,p.respects S T]

theorem orbit (S : Symmetries A) (T : Symmetries X)
    {D : A → A} (hc : Continuous D) (hd : ∀ x, f (D x) = f x) {o m b : A}
    (hb : S.flip m o = b) :
    D b = S.flip m (S.flip o (D o)) := by
  simpa [hb] using p.commute S T hc hd o m o

end Covering
end
end PolarHeat
