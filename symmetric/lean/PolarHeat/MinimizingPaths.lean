/-
Count geodesics only on the unit interval, independent of any continuations.
-/
import PolarHeat.MidpointInjective
import PolarHeat.Hinged

open Set
namespace PolarHeat
noncomputable section

variable {X : Type*} [MetricSpace X] {γ η : ℝ → X} {r : ℝ} {a y : X}

open LocalFlats

/-- Constant-speed minimizing paths, identified by their values on the unit interval. -/
def routes (a y : X) : Set (Icc (0:ℝ) 1 → X) :=
  {f | ∃ γ : ℝ → X, Segment γ ∧ γ 0 = a ∧ γ 1 = y ∧ f = fun t : Icc (0:ℝ) 1 => γ t}

lemma routes.infinite (hm : (routes a y).Infinite) (hr : 0 < r) (hu : ShortUnique X r) :
    (Bridge.midpoints a y).Infinite := by
  let m : Icc (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
  have hi : InjOn (fun f : Icc (0:ℝ) 1 → X => f m) (routes a y) := by
    rintro _ ⟨γ,hg,h₀,h₁,rfl⟩ _ ⟨η,he,k₀,k₁,rfl⟩ h
    funext s
    exact hg.midpoint_unique he (h₀.trans k₀.symm) (h₁.trans k₁.symm) h hr hu s.property
  apply (hm.image hi).mono
  rintro _ ⟨_,⟨γ,hg,rfl,rfl,rfl⟩,rfl⟩
  change dist (γ 0) (γ (1/2)) = _ ∧ dist (γ (1/2)) (γ 1) = _
  constructor
  · rw [advance hg (by simp) m.property m.property.1];dsimp [m];ring
  rw [advance hg m.property (by simp) m.property.2];dsimp [m];ring

end
end PolarHeat
