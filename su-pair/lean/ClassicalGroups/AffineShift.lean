/-
The translated jet of a small affine change of invariant functions.
-/
import ClassicalGroups.ExactDisplacement

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace Scene

variable (S : Scene G E V) {f : E → ℝ}

def shift (f d : E → ℝ) (t : ℝ) (x : E) := f x + t * d x

variable {d : E → ℝ}

theorem shift_smooth (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ d) (t : ℝ) :
    ContDiff ℝ ∞ (shift f d t) := hf.add (contDiff_const.mul hd)

omit [IsTopologicalGroup G] in
theorem shift_inv (hi : S.Inv f) (hj : S.Inv d) (t : ℝ) :
    S.Inv (shift f d t) :=
  fun g x hx => by rw [shift,shift,hi g _ hx,hj g _ hx]

omit [IsTopologicalGroup G] in
theorem shift_diff (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ d) (t : ℝ) (x : E) :
    S.diff (shift f d t) x = S.diff f x + t • S.diff d x := by
  have h := ((S.derivative hf x).add ((S.derivative hd x).const_smul t)).fderiv
  exact h

def taylor (f d : E → ℝ) (z : ℝ × E × V) :=
  rem2 (shift f d z.1 ∘ S.move z.2.1) z.2.2

omit [IsTopologicalGroup G] in
theorem taylor_smooth [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (S.taylor f d) := by
  have h : ContDiff ℝ ∞ (fun w : (ℝ × E × V) × V => S.move w.1.2.1 w.2) :=
    S.smooth.comp (contDiff_fst.snd.fst.prodMk contDiff_snd)
  apply rem2_smooth (f := fun z : ℝ × E × V => shift f d z.1 ∘ S.move z.2.1) _ contDiff_snd.snd
  exact (hf.comp h).add (contDiff_fst.fst.mul (hd.comp h))

theorem taylor_equiv [FiniteDimensional ℝ V] (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ d)
    (hi : S.Inv f) (hj : S.Inv d) (g : G) (t : ℝ) (x : E) (v : V) (hx : x ∈ S.K) :
    S.taylor f d (t,S.a.act g x,S.b.act g v) =
      (S.b.hom S.b.dual).act g (S.taylor f d (t,x,v)) :=
  rem2_equiv ((shift_smooth hf hd t).comp (S.smooth_move x))
    ((shift_smooth hf hd t).comp (S.smooth_move _)) S.b g (S.inv_move (S.shift_inv hi hj t) g hx) v

omit [IsTopologicalGroup G] in
theorem taylor_eq [FiniteDimensional ℝ V] (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ d)
    (t : ℝ) (x : E) (v : V) :
    shift f d t (S.move x v) = f x + t * d x + (S.diff f x v + t * S.diff d x v) +
      S.taylor f d (t,x,v) v v := by
  have h := rem2_exact ((shift_smooth hf hd t).comp (S.smooth_move x)) v
  change shift f d t (S.move x v) = shift f d t (S.move x 0) +
    S.diff (shift f d t) x v + S.taylor f d (t,x,v) v v at h
  rw [S.zero,S.shift_diff hf hd] at h
  exact h

end Scene
end
end HeatKernel.ClassicalGroups.Matching
