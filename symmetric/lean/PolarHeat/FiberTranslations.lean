/-
A transversal of periods indexes every fiber and acts by translations on the common flat.
-/
import PolarHeat.PolarCover
import PolarHeat.SymmetryLift

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open MeasureTheory

variable {X A : Type} [MetricSpace X] [MetricSpace A] {L Q : Submodule ℤ V}
    {P : LocalFlats X L} {M : LocalFlats A Q} {T : Transvection P} {B : Transvection M}
    {p : A → X} {ι : Type} [Fintype ι] {W : ι → V}


namespace PolarCover
variable (c : PolarCover T B p)
include c

omit [InnerProductSpace ℝ V] in
lemma move {b a : A} (h : p b = p a) :
    ∃ m w, B.S.flip m B.pole = a ∧ p w = T.pole ∧ B.S.flip m (B.S.flip B.pole w) = b := by
  obtain ⟨g,hg,h0,h1⟩ := c.upstairs B.pole a
  let m := g (1/2)
  have hm : B.S.flip m B.pole = a := by rw [← h0,B.S.midpoint hg,h1]
  refine ⟨m,B.S.flip B.pole (B.S.flip m b),hm,?_,?_⟩
  · rw [c.respects B.S T.S,c.respects B.S T.S,h,← hm,c.respects B.S T.S,
      T.S.involution c.downstairs _ _,T.S.center,c.pole]
  rw [B.S.involution c.upstairs _ _,B.S.involution c.upstairs _ _]

omit [Fintype ι] in
theorem translations (tr : Transversal L Q W) :
    ∃ U : ι → A ≃ᵢ A, FiniteCover p U ∧ ∀ i x, U i (B.chart x) = B.chart (x-W i) := by
  choose U hu hd using fun i => c.enumerate _ (tr.periods i)
  haveI : PreconnectedSpace A := c.upstairs.connected
  refine ⟨U,⟨c.toCovering,?_,?_⟩,?_⟩
  · intro a i j h
    apply c.pole_injective tr
    have he := c.agree (U i).continuous (U j).continuous ⟨a,h⟩
      (fun x => (hd i x).trans (hd j x).symm)
    simpa only [hu] using congrFun he B.pole
  · intro a b
    refine ⟨fun h => ?_,?_⟩
    · obtain ⟨m,w,hm,hw,he⟩ := c.move h
      obtain ⟨i,hi⟩ := c.pole_fiber tr hw
      exact ⟨i,by rw [c.orbit B.S T.S (U i).continuous (hd i) hm,hu,hi,he]⟩
    rintro ⟨i,rfl⟩
    exact hd i a
  intro i x
  have ht : U i (B.shift x (B.chart 0)) = B.shift x (U i (B.chart 0)) :=
    c.commute B.S T.S (U i).continuous (hd i) _ _ _
  rw [B.on_flat,add_zero,M.center _ _ B.mem,hu,B.on_flat] at ht
  simpa only [sub_eq_add_neg] using ht

end PolarCover
end
end PolarHeat
