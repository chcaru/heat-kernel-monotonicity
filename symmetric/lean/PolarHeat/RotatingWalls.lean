/-
Recover rotations on both signs using periodicity of the chart.
-/
import PolarHeat.WeylCoroots
import PolarHeat.PolarCover

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {x y z : V}


variable {X : Type} [MetricSpace X] {M : LocalFlats X Q} {a : X} {f : V → X}

lemma Rotation.other (h : Rotation f x a) (hf : f ∈ M.charts a) (hx : (2:ℝ) • x ∈ Q) :
    Rotation f (-x) a := by
  obtain ⟨g,hc,hi,h0,ha,hfix,he⟩ := h.orbit
  refine ⟨g,hc,hi,h0,ha,?_,?_⟩
  · intro t y hy
    rw [inner_neg_left,norm_neg] at hy
    rw [← M.period _ _ hf y _ (Q.neg_mem hx)]
    apply hfix
    rw [sub_neg_eq_add,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linarith
  intro y
  rw [he,Mirror.linear_eq,Mirror.linear_eq]
  simp [neg_div]

omit [Fintype ι] in
lemma both.rotation (hf : f ∈ M.charts a) (p : Periods R L Q)
    (rot : ∀ i,Rotation f (axis R i) a) (hx : x ∈ both R) : Rotation f ((1/2:ℝ) • x) a := by
  have he (i : ι) : (1/2:ℝ) • corootOf (R i).a = axis R i := by
    rw [corootOf,axis,smul_smul]; congr 1;ring
  obtain ⟨i,rfl|rfl⟩ := hx
  · rw [he]; exact rot i
  rw [smul_neg,he]
  exact (rot i).other hf (p.coroot i)

lemma root_chart (h : CentralForm R L) (w : Weyl R)
    {N : LocalFlats X (corootSpan R)} (hf : f ∈ N.charts a)
    (hc : N.CompleteChart f) (rot : ∀ i, Rotation f (axis R i) a) : RootChart N a f :=
  ⟨hf,hc,both R,both.crystal h w,both.span,fun _ => both.rotation hf h.periods rot⟩
end
end PolarHeat
