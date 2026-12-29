/-
Geometry of a polar covering. A single maximal flat contains the
fiber of the pole. Propagate to every other fiber by point symmetries.
-/
import PolarHeat.FiniteCover
import PolarHeat.FlatShift
import PolarHeat.CosetSystem
import PolarHeat.ManyPaths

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


structure PolarCover (T : Transvection P) (B : Transvection M) (p : A → X) : Prop extends
    Covering p where
  projects : ∀ v, p (B.chart v) = T.chart v
  through : ∀ b, p b = T.pole → ∃ v, B.chart v = b
  deck : ∀ b, p b = T.pole → ∃ e : A ≃ᵢ A, e B.pole = b ∧ ∀ y, p (e y) = p y
  complete : M.CompleteChart B.chart

namespace PolarCover
variable (c : PolarCover T B p)
include c

omit [InnerProductSpace ℝ V] in
lemma pole : p B.pole = T.pole := by
  simpa only [M.center _ _ B.mem,P.center _ _ T.mem] using c.projects 0

omit [InnerProductSpace ℝ V] in
lemma enumerate (z : V) (hz : z ∈ L) :
    ∃ e : A ≃ᵢ A, e B.pole = B.chart (-z) ∧ ∀ y, p (e y) = p y := by
  apply c.deck
  rw [c.projects,← zero_sub, P.period _ _ T.mem _ z hz,P.center _ _ T.mem]

omit [InnerProductSpace ℝ V] [Fintype ι] in
lemma pole_fiber (tr : Transversal L Q W) {b : A} (he : p b = T.pole) :
    ∃ i, B.chart (-W i) = b := by
  obtain ⟨v,rfl⟩ := c.through b he
  rw [c.projects] at he
  obtain ⟨w,hw,hn⟩ := P.overlap _ _ T.mem _ T.mem v 0 (he.trans (P.center _ _ T.mem).symm)
  rw [norm_zero,norm_eq_zero,sub_eq_zero] at hn
  obtain ⟨i,hi⟩ := tr.complete (-v) (L.neg_mem (hn.symm ▸ hw))
  refine ⟨i,?_⟩
  have he : v - -W i ∈ Q := by convert! Q.neg_mem hi using 1;abel
  simpa using M.period _ _ B.mem v _ he

omit [Fintype ι] in
lemma pole_injective (tr : Transversal L Q W) :
    Function.Injective (fun i => B.chart (-W i)) := by
  intro i j h
  exact tr.unique i j (by simpa [sub_eq_add_neg,add_comm] using c.complete.period_of_eq _ _ h)

end PolarCover
end
end PolarHeat
