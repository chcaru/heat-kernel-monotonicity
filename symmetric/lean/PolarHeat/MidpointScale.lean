/-
Point symmetries and the transvection speed estimate give radial contractions with a lower distance bound.
-/
import PolarHeat.GlobalSpeed
import PolarHeat.Hinged

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}

/-- Doubling at any base point is globally two-Lipschitz. -/
theorem RadialMetric.double_dist (D : RadialMetric R T) (u v z : X) :
    dist (T.S.flip u z) (T.S.flip v z) ≤ 2*dist u v := by
  obtain ⟨γ,hγ,hu,hv⟩ := M.joining u v
  obtain ⟨f,hf,w,-,hw,he⟩ := M.lift_segment hγ
  obtain ⟨e,rfl⟩ := D.conjugate _ _ hf
  obtain ⟨z,rfl⟩ := e.surjective z
  rw [← hu,← hv,← hw]
  have h₀ := M.center _ _ hf
  have h₁ := he 1 ⟨zero_le_one,le_rfl⟩
  rw [one_smul,Function.comp_apply] at h₁
  rw [Function.comp_apply] at h₀
  rw [← h₀,h₁,← Symmetries.equivariant M.joining,← Symmetries.equivariant M.joining,e.dist_eq]
  have hq := D.speed (T.rev 0 z) ((2:ℝ) • w)
  rw [Transvection.shift,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul,
    IsometryEquiv.mul_apply,← IsometryEquiv.mul_apply (T.rev 0) (T.rev 0),T.rev_rev,norm_smul,
    Real.norm_of_nonneg two_pos.le,dist_comm] at hq
  exact hq

namespace Bridge

/-- Contract a configuration toward the base point without losing its angular distances. -/
lemma half_point (S : Symmetries X) (j : Joined X) (b a : X) :
    ∃ x, dist b x = dist b a / 2 ∧ S.flip x b = a := by
  obtain ⟨g,h,rfl,rfl⟩ := j b a
  exact ⟨g (1/2),(segment_mid h).1,S.midpoint h⟩

def fraction (n : ℕ) := (1/2:ℝ)^n

lemma contraction (D : RadialMetric R T) (b : X) (n : ℕ) :
    ∃ f : X → X, (∀ a, dist b (f a) = fraction n * dist b a) ∧
      ∀ a x, fraction n * dist a x ≤ dist (f a) (f x) := by
  induction n with
  | zero => exact ⟨id,by simp [fraction],by simp [fraction]⟩
  | succ n ih =>
    obtain ⟨f,hb,hf⟩ := ih
    choose g hg he using half_point T.S M.joining b
    have hs : fraction (n+1) = fraction n / 2 := by unfold fraction;rw [pow_succ];ring
    refine ⟨g ∘ f,fun a => ?_,fun a x => ?_⟩
    · rw [Function.comp_apply,hg,hb,hs];ring
    simp only [Function.comp_apply,hs]
    have hh := D.double_dist (g (f a)) (g (f x)) b
    rw [he,he] at hh
    linarith [hf a x]
end Bridge
end
end PolarHeat
