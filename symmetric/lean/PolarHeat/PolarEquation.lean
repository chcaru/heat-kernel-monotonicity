/-
The scalar heat equation on the open polar chamber, expressed solely with positive-time slices.
-/
import PolarHeat.PositiveShift

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {s : ℝ}

def slice (u : Field V) (s : ℝ) (x : V) := u (s,x)

omit [FiniteDimensional ℝ V] in
lemma slice_smooth (hu : ContDiff ℝ ∞ u) (s : ℝ) : ContDiff ℝ ∞ (slice u s) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

omit [FiniteDimensional ℝ V] in
lemma slice_grad (hu : ContDiff ℝ ∞ u) (s : ℝ) (x p : V) :
    D (spatial p) u (s,x) = fderiv ℝ (slice u s) x p :=
  (grad_line hu _ _ _).unique
    (fixed_line ((slice_smooth hu s).differentiable (by simp) _) p)

omit [FiniteDimensional ℝ V] in
lemma slice_hess (hu : ContDiff ℝ ∞ u) (s : ℝ) (x p : V) :
    D (spatial p) (D (spatial p) u) (s,x) = second (slice u s) x p p := by
  have he := grad_line (smoothD hu (spatial p)) s x p
  simp only [slice_grad hu] at he
  have hs : ContDiff ℝ 2 (slice u s) := by simpa using contDiff_infty.mp (slice_smooth hu s) 2
  exact he.unique (fixed_second hs x p p)

omit [FiniteDimensional ℝ V] in
lemma slice_time (hu : ContDiff ℝ ∞ u) (s : ℝ) (x : V) :
    HasDerivAt (fun t => u (t,x)) (D clock u (s,x)) s :=
  (hu.differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

def radialOp (R : ι → Factor V) (f : V → ℝ) (x : V) :=
  (∑ i, let v := stdOrthonormalBasis ℝ V i; second f x v v) +
    ∑ i, (R i).m * π * cot ((R i).phase x) * fderiv ℝ f x (R i).a

lemma slice_generator (hu : ContDiff ℝ ∞ u) (s : ℝ)
    (hr : ∀ i, ¬ (R i).Singular x) :
    generator R u (s,x) = radialOp R (slice u s) x := by
  simp only [generator,laplace,radialOp,Factor.drift,if_neg (hr _),slice_hess hu,slice_grad hu]

structure Equation (F : Set (Mirror V)) (R : ι → Factor V) (G : ℝ → V → ℝ) : Prop where
  regular : ∀ i, Regular F (R i)
  normal : ∀ t, 0 < t → ∀ i x, (R i).Singular x → fderiv ℝ (G t) x (R i).a = 0
  mirror : ∀ t, 0 < t → ∀ w ∈ F, ∀ x, G t (w.flip x) = G t x
  heat : ∀ t, 0 < t → ∀ x, InteriorPoint F x →
    HasDerivAt (fun s => G s x) (radialOp R (G t) x) t
end
end PolarHeat.PDE
