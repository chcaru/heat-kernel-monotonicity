/-
Symmetry of a translated atlas and of the differential of an invariant function.
-/
import ClassicalGroups.HaarSelection

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure Scene (G E V : Type) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    extends Atlas E V where
  a : Rep G E
  b : Rep G V
  mem : ∀ g, MapsTo (a.act g) K K
  equiv : ∀ g x v, x ∈ K → move (a.act g x) (b.act g v) = a.act g (move x v)

namespace Scene

variable (S : Scene G E V) {f : E → ℝ}

def Inv (f : E → ℝ) := ∀ g x, x ∈ S.K → f (S.a.act g x) = f x

omit [IsTopologicalGroup G] in
theorem inv_move (hi : S.Inv f) (g : G) {x : E} (hx : x ∈ S.K) (v : V) :
    f (S.move (S.a.act g x) (S.b.act g v)) = f (S.move x v) := by
  rw [S.equiv g x _ hx,hi _ _ ((S.stay _ _).mpr hx)]

theorem diff_equiv (hf : ContDiff ℝ ∞ f) (hi : S.Inv f) (g : G) {x : E} (hx : x ∈ S.K) :
    S.diff f (S.a.act g x) = S.b.dual.act g (S.diff f x) := by
  have h := S.derivative hf (S.a.act g x)
  have h' : HasFDerivAt (f ∘ S.move (S.a.act g x)) (S.diff f (S.a.act g x))
      (S.b.act g 0) := by rwa [map_zero]
  have ht := h'.comp (0:V) (S.b.act g).hasFDerivAt
  have he : (f ∘ S.move (S.a.act g x)) ∘ S.b.act g = f ∘ S.move x :=
    funext (S.inv_move hi g hx)
  rw [he] at ht
  exact S.b.ext_on Rep.scalar (fun v => DFunLike.congr_fun (ht.unique (S.derivative hf x)) v)

end Scene
end
end HeatKernel.ClassicalGroups.Matching
