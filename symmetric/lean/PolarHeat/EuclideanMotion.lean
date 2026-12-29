/-
Point reversals in Euclidean coordinates force translation by the label at one point.
-/
import PolarHeat.SliceMotion

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {X : Type} [MetricSpace X] {U : Type} [MetricSpace U]
    {Y : Piece R L → Type} [∀ i, MetricSpace (Y i)]
    {s t : Piece R L}

namespace Presentation
variable (p : Presentation X U R L Y) (d : Decomposition R L)


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mirror (e : Y s ≃ᵢ E) (m a : Y s) :
    e ((p.component s).flip m a) = e m + e m - e a := by
  let v := (2:ℝ) • (e m - e a)
  let γ := fun t : ℝ => e.symm (e a + t • v)
  have h : Segment γ := by
    intro t _ u _
    simp only [γ,e.symm.dist_eq,dist_add_left,zero_smul,one_smul,dist_zero_left]
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
  have he : γ (1/2) = m := by
    apply e.injective
    rw [show γ (1/2) = _ from rfl,e.apply_symm_apply]
    unfold v
    module
  have h₀ : γ 0 = a := by simp [γ]
  have hm := (p.component s).midpoint h
  rw [he,h₀] at hm
  rw [hm]
  simp only [γ,e.apply_symm_apply,one_smul,v]
  module

lemma translation (e : Y s ≃ᵢ E) (hz : z ∈ L) (a b : Y s) :
    e (p.act s z b) - e b = e (p.act s z a) - e a := by
  obtain ⟨T,-,ha,hb,m,rfl⟩ := p.transport hz s a b
  rw [← hb]
  conv_lhs => rhs;rw [← ha]
  simp only [Function.comp_apply,p.mirror e]
  abel


end Presentation
end
end PolarHeat.Deck
