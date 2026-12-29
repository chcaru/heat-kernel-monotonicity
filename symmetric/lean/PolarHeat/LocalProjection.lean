/-
Distances under metric covering maps, using short lifts and
subdivision. The spaces may have infinitely many sheets.
-/
import PolarHeat.LocalFlats

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    {a b : A} {x y : X} {f : A → X} {r : ℝ}


def Joined (A : Type*) [MetricSpace A] := ∀ a b : A, ∃ g, Segment g ∧ g 0 = a ∧ g 1 = b

structure Covering (f : A → X) : Prop where
  onto : Function.Surjective f
  upstairs : Joined A
  downstairs : Joined X
  charts : ∃ r, 0 < r ∧
    (∀ a b, dist a b < r → dist (f a) (f b) = dist a b) ∧
    (∀ a x, dist (f a) x < r → ∃ b, f b = x ∧ dist a b < r)

namespace Covering
variable (p : Covering f)
include p

lemma short (a b : A) : dist (f a) (f b) ≤ dist a b := by
  obtain ⟨g,hg,rfl,rfl⟩ := p.upstairs a b
  obtain ⟨r,hr,he,-⟩ := p.charts
  obtain ⟨h,hp,-,ht⟩ := scale_step hr (dist (g 0) (g 1))
  have h₀ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  refine scaled_induction (P := fun t => dist (f (g 0)) (f (g t)) ≤ dist (g 0) (g t))
    hp ?_ ?_ 1 (by simp)
  · intro t h₁ h₂
    exact (he _ _ (by rw [hg _ h₀ _ h₁,zero_sub,abs_neg,abs_of_nonneg h₁.1]
                      exact (mul_le_mul_of_nonneg_right h₂ dist_nonneg).trans_lt ht)).le
  intro t h₁ h₂ _ h₃
  have h₄ : t-h ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [h₁.2]⟩
  have hs : dist (g (t-h)) (g t) < r := by
    rw [hg _ h₄ _ h₁,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_right (by linarith : h ≤ 2*h) dist_nonneg).trans_lt ht
  rw [← hg.between h₄ h₁ (by linarith)]
  exact (dist_triangle _ (f (g (t-h))) _).trans (add_le_add h₃ (he _ _ hs).le)

lemma lift (a : A) (x : X) : ∃ b, f b = x ∧ dist a b = dist (f a) x := by
  obtain ⟨g,hg,hg₀,rfl⟩ := p.downstairs (f a) x
  obtain ⟨r,hr,he,hl⟩ := p.charts
  obtain ⟨h,hp,-,ht⟩ := scale_step hr (dist (g 0) (g 1))
  have h₀ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  refine scaled_induction (P := fun t => ∃ b, f b = g t ∧ dist a b = dist (f a) (g t))
    hp ?_ ?_ 1 (by simp)
  · intro t h₁ h₂
    have hh : dist (f a) (g t) < r := by
      rw [← hg₀,hg _ h₀ _ h₁,zero_sub,abs_neg,abs_of_nonneg h₁.1]
      exact (mul_le_mul_of_nonneg_right h₂ dist_nonneg).trans_lt ht
    obtain ⟨b,hb,hb'⟩ := hl _ _ hh
    exact ⟨b,hb,by rw [← he _ _ hb',hb]⟩
  rintro t h₁ h₂ _ ⟨c,hc,hc'⟩
  have h₄ : t-h ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [h₁.2]⟩
  have hs : dist (f c) (g t) < r := by
    rw [hc,hg _ h₄ _ h₁,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_right (by linarith : h ≤ 2*h) dist_nonneg).trans_lt ht
  obtain ⟨b,hb,hb'⟩ := hl _ _ hs
  refine ⟨b,hb,le_antisymm ((dist_triangle _ c _).trans ?_) (by rw [← hb];exact p.short _ _)⟩
  rw [hc',← he _ _ hb',hc,hb,← hg₀,hg.between h₄ h₁ (by linarith)]

theorem least {Z : Type*} {S : Set Z} {g : Z → A}
    (a b : A) (hf : ∀ y, f y = f b ↔ y ∈ g '' S) :
    IsLeast ((fun z => dist a (g z)^2) '' S) (dist (f a) (f b)^2) := by
  constructor
  · obtain ⟨c,hc,hd⟩ := p.lift a (f b)
    obtain ⟨z,hz,rfl⟩ := (hf c).mp hc
    exact ⟨z,hz,congrArg (· ^ 2) hd⟩
  rintro _ ⟨z,hz,rfl⟩
  have he := (hf _).mpr ⟨z,hz,rfl⟩
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (by rw [← he];exact p.short _ _)

end Covering
end
end PolarHeat
