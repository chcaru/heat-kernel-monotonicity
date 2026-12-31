/-
Pointwise discreteness of all deck maps of a connected Riemannian cover.
-/
import PolarHeat.TransvectionNormalizer

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

theorem LocalCover.discrete [ConnectedSpace A] (c : LocalCover p) :
    IsDiscrete {f : A → A | Continuous f ∧ ∀ y, p (f y) = p y} := by
  obtain ⟨x⟩ := (inferInstance : Nonempty A)
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro f ⟨hf,hp⟩
  obtain ⟨r,hr,hi⟩ := c.2.2 (f x)
  refine ⟨(fun g : A → A => g x) ⁻¹' ball (f x) r,
    isOpen_ball.preimage (show Continuous (fun g : A → A => g x) from continuous_apply x),?_⟩
  ext g
  constructor
  · rintro ⟨hg,hc,he⟩
    have hd := hi (g x) hg (f x) (mem_ball_self hr)
    rw [he,hp,dist_self] at hd
    exact c.2.1.eq_of_comp_eq hc hf (funext fun a => (he a).trans (hp a).symm) x
      (dist_eq_zero.mp hd.symm)
  rintro rfl
  exact ⟨mem_ball_self hr,hf,hp⟩
end
end PolarHeat.Riemann
