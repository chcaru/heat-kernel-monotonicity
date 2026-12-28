/-
Conjugation-equivariant isotopies on the group, represented by jointly smooth ambient maps.
-/
import ClassicalGroups.SmallMatching

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace Scene

variable (S : Scene G E V) {f : E → ℝ}

def segment := Icc (0:ℝ) 1

def Through (C : Set E) (u : ℝ × E → E) : Prop :=
  (∀ x ∈ S.K, u (0,x) = x) ∧
  ∀ t ∈ segment, ∀ x ∈ S.K, ContDiffAt ℝ ∞ u (t,x) ∧ u (t,x) ∈ S.K ∧
    (x ∈ C → u (t,x) = x) ∧ ∀ g, u (t,S.a.act g x) = S.a.act g (u (t,x))

def Isotopic (C : Set E) (u v : ℝ × E → E) : Prop :=
  S.Through C u ∧ S.Through C v ∧
  ∀ t ∈ segment, ∀ x ∈ S.K, v (t,u (t,x)) = x ∧ u (t,v (t,x)) = x

def Equivalent (C : Set E) (f d : E → ℝ) : Prop :=
  ∃ (u v : ℝ × E → E) (p : ℝ ≃o ℝ), S.Isotopic C u v ∧
    ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ p.symm ∧ ∀ x ∈ S.K, d (u (1,x)) = p (f x)

variable {S} {C : Set E} {u v a b : ℝ × E → E} {d h : E → ℝ}

def chain (u v : ℝ × E → E) (z : ℝ × E) := v (z.1,u z)

omit [IsTopologicalGroup G] in
theorem Through.chain (hu : S.Through C u) (hv : S.Through C v) :
    S.Through C (Scene.chain u v) := by
  refine ⟨fun x hx => ?_,fun t ht x hx => ?_⟩
  · rw [Scene.chain,hu.1 x hx,hv.1 x hx]
  obtain ⟨hs,hm,he,hg⟩ := hu.2 t ht x hx
  obtain ⟨hs',hm',he',hg'⟩ := hv.2 t ht _ hm
  refine ⟨hs'.comp (f := fun z => (z.1,u z)) (t,x) (contDiffAt_fst.prodMk hs),hm',fun h => ?_,fun g => ?_⟩
  · rw [Scene.chain,he h,hv.2 t ht x hx |>.2.2.1 h]
  · simp only [Scene.chain,hg,hg']

omit [IsTopologicalGroup G] in
theorem Equivalent.refl (S : Scene G E V) (C : Set E) (f : E → ℝ) :
    S.Equivalent C f f := by
  have he : S.Through C Prod.snd := ⟨fun _ _ => rfl,fun _ _ _ hx =>
    ⟨contDiffAt_snd,hx,fun _ => rfl,fun _ => rfl⟩⟩
  exact ⟨_,_,OrderIso.refl _,⟨he,he,fun _ _ _ _ => ⟨rfl,rfl⟩⟩,contDiff_id,contDiff_id,fun _ _ => rfl⟩


omit [IsTopologicalGroup G] in
theorem Equivalent.symm (he : S.Equivalent C f d) : S.Equivalent C d f := by
  obtain ⟨u,v,p,⟨hu,hv,hi⟩,hp,hp',he⟩ := he
  refine ⟨v,u,p.symm,⟨hv,hu,fun t ht x hx => (hi t ht x hx).symm⟩,hp',hp,fun x hx => ?_⟩
  have ht : (1:ℝ) ∈ segment := ⟨zero_le_one,le_rfl⟩
  apply p.injective
  rw [← he _ (hv.2 1 ht x hx).2.1,(hi 1 ht x hx).2,p.apply_symm_apply]

omit [IsTopologicalGroup G] in
theorem Equivalent.trans (e1 : S.Equivalent C f d) (e2 : S.Equivalent C d h) :
    S.Equivalent C f h := by
  obtain ⟨u,v,p,⟨hu,hv,hi⟩,hp,hp',e1⟩ := e1
  obtain ⟨a,b,q,⟨ha,hb,hj⟩,hq,hq',e2⟩ := e2
  refine ⟨_,_,p.trans q,⟨hu.chain ha,hb.chain hv,?_⟩,hq.comp hp,hp'.comp hq',?_⟩
  · intro t ht x hx
    simp only [chain,(hj t ht _ (hu.2 t ht x hx).2.1).1,(hi t ht x hx).1,
      (hi t ht _ (hb.2 t ht x hx).2.1).2,(hj t ht x hx).2]
    exact ⟨trivial,trivial⟩
  · intro x hx
    have ht : (1:ℝ) ∈ segment := ⟨zero_le_one,le_rfl⟩
    rw [chain,e2 _ (hu.2 1 ht x hx).2.1,e1 _ hx]
    rfl

end Scene
end
end HeatKernel.ClassicalGroups.Matching
