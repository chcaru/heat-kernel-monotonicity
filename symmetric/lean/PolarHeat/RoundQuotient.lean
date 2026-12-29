/-
Identify a locked slice isometrically with the simultaneous antipodal quotient, in the correct dimension.
-/
import PolarHeat.RoundMotion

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

open Round Module

namespace Presentation.RoundLabel
attribute [local instance] normed inner finite
variable {p : Presentation X U R L Y} (a : p.RoundLabel s i j) (h : Lock R L i j)
    (q : Periods R L Q) (w : within L s.val = diagonal R i j) (d : Decomposition R L)


include h q w d in
theorem quotient_dist (x y : Y s) :
    dist (p.image s x) (p.image s y) ^ 2 =
      min (Round.cost a.radius (a.e x) (a.e y))
        (Round.cost a.radius (a.e x) (anti (a.e y))) := by
  have hs := p.dist_quotient d s x y
  apply le_antisymm
  · apply le_min
    · have hj := hs.2 ⟨0,(within L s.val).zero_mem,rfl⟩
      rwa [gap,p.identity,a.metric] at hj
    have hm : axis R i + axis R j ∈ within L s.val := by
      rw [w];exact Submodule.subset_span (Set.mem_insert ..)
    have hj := hs.2 ⟨_,hm,rfl⟩
    rwa [gap,a.metric,a.flip h q w] at hj
  obtain ⟨z,hz,e⟩ := hs.1
  rw [← e,gap,a.metric]
  rcases a.action h q w hz y with he|he
  · rw [he];exact min_le_left _ _
  rw [he];exact min_le_right _ _

include h q w d a in
theorem joint : Joint (p.Component s) := by
  have hn : 3 ≤ finrank ℝ a.E := by
    have ha : (2:ℝ) < (finrank ℝ a.E:ℝ) := by rw [a.dimension];linarith [q.pos i]
    exact_mod_cast ha
  refine ⟨a.E,inferInstance,inferInstance,inferInstance,hn,a.radius,a.positive q,
    p.image s ∘ a.e.symm,(p.onto _).comp a.e.symm.surjective,fun x y => ?_⟩
  simp only [Function.comp_apply,a.quotient_dist h q w d,Equiv.apply_symm_apply]

end Presentation.RoundLabel
end
end PolarHeat.Deck
