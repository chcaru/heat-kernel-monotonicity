/-
The Riemannian length distance equals the quotient norm distance, including at cuts.
-/
import PolarHeat.TorusLength
import PolarHeat.TorusLift

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


variable [ChartedSpace E (Flat L)] {e g : OpenPartialHomeomorph (Flat L) E}
    {p : Flat L} {v : E}

namespace Atlas

variable [IsManifold 𝓘(ℝ,E) ∞ (Flat L)]

lemma lower (h : Atlas L) (x y : Flat L) :
    letI := h.tensor
    edist x y ≤ riemannianEDist 𝓘(ℝ,E) x y := by
  letI := h.tensor
  by_contra! he
  obtain ⟨γ,hx,hy,hg,hl,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt he zero_lt_one
  obtain ⟨c,rfl,hc⟩ := h.lift_path hg
  rw [h.project_length c hc] at hl
  apply hl.not_ge
  calc
    edist x y = edist (proj L (c 0)) (proj L (c 1)) := by rw [← hx,← hy]; rfl
    _ ≤ edist (c 0) (c 1) := by
      rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm,← map_sub]
      exact ENNReal.ofReal_le_ofReal (proj_short _ _)
    _ ≤ pathELength 𝓘(ℝ,E) c 0 1 := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ,E))]
      exact riemannianEDist_le_pathELength hc.contMDiffOn rfl rfl zero_le_one

variable [FiniteDimensional ℝ E]

lemma upper (h : Atlas L) (x y : Flat L) :
    letI := h.tensor
    riemannianEDist 𝓘(ℝ,E) x y ≤ edist x y := by
  letI := h.tensor
  obtain ⟨v,hv,hc⟩ := short_lift (y - x)
  obtain ⟨u,rfl⟩ := (show Function.Surjective (proj L) from QuotientAddGroup.mk_surjective) x
  have hy : proj L (v + u) = y := by rw [map_add,hv,sub_add_cancel]
  have he : edist (proj L u) y = riemannianEDist 𝓘(ℝ,E) u (v + u) := by
    rw [← IsRiemannianManifold.out,edist_comm,edist_comm u,edist_dist,edist_dist,dist_eq_norm,
      dist_eq_norm,add_sub_cancel_right,← hv,cell_dist.mp hc]
  by_contra! hq
  rw [he] at hq
  obtain ⟨γ,hx,hz,hg,hl,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hq zero_lt_one
  rw [← h.project_length γ hg] at hl
  exact hl.not_ge (riemannianEDist_le_pathELength
    (((h.proj_smooth.of_le (by simp)).comp hg).contMDiffOn)
    (congrArg (proj L) hx) ((congrArg (proj L) hz).trans hy) zero_le_one)

theorem distance (h : Atlas L) :
    letI := h.tensor
    IsRiemannianManifold 𝓘(ℝ,E) (Flat L) := by
  letI := h.tensor
  exact ⟨fun x y => le_antisymm (h.lower x y) (h.upper x y)⟩

end Atlas
end
end PolarHeat.Riemann.Torus
