/-
A scalar equation on the open chamber implies the differentiated
equation on each closed face in every tangent direction.
-/
import PolarHeat.Approach

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

def laplace (u : Field V) (z : ℝ × V) :=
  ∑ i, let v := spatial (stdOrthonormalBasis ℝ V i); D v (D v u) z

def generator (R : ι → Factor V) (u : Field V) (z : ℝ × V) :=
  laplace u z + ∑ i, (R i).drift u z

def interaction (R : ι → Factor V) (u : Field V) (z : ℝ × V) (p : V) :=
  ∑ i, (R i).weight z.2 * ⟪(R i).a,p⟫ * D (spatial (R i).a) u z

structure Flow (F : Set (Mirror V)) (R : ι → Factor V) (u : Field V) : Prop where
  smooth : ContDiff ℝ ∞ u
  normal : ∀ i, (R i).Neumann u
  regular : ∀ i, Regular F (R i)
  equation : ∀ z, 0 < z.1 → InteriorPoint F z.2 → D clock u z = generator R u z

lemma Flow.boundary (h : Flow F R u) (hf : F.Finite) (hc : InteriorPoint F c)
    (hz : 0 < z.1) (hx : z.2 ∈ region F) : D clock u z = generator R u z := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (along_cont (smoothD h.smooth clock) z (c-z.2))
    (g := fun t : ℝ => generator R u (z + t • spatial (c-z.2))) ?_ ?_
  · unfold generator laplace
    refine Tendsto.add (tendsto_finsetSum _ ?_) (tendsto_finsetSum _ ?_)
    · exact fun _ _ => along_cont (smoothD (smoothD h.smooth _) _) _ _
    · exact fun i _ => (h.regular i).drift hf hx hc h.smooth (h.normal i)
  filter_upwards [approach hf hx hc] with t ht
  exact h.equation _ (by simpa [spatial] using hz) ht

lemma derivative_laplace (hu : ContDiff ℝ ∞ u) (z : ℝ × V) (p : V) :
    HasDerivAt (fun t : ℝ => laplace u (z + t • spatial p))
      (laplace (D (spatial p) u) z) 0 := by
  unfold laplace
  apply HasDerivAt.fun_sum
  intro i _
  simp only [← commute_sq hu (spatial p)]
  exact at_zero (smoothD (smoothD hu _) _) _ _

lemma derivative_generator (hu : ContDiff ℝ ∞ u)
    (hp : ∀ i, (R i).Singular z.2 → ⟪(R i).a,p⟫ = 0) :
    HasDerivAt (fun t : ℝ => generator R u (z + t • spatial p))
      (generator R (D (spatial p) u) z - interaction R u z p) 0 := by
  unfold generator interaction
  rw [add_sub_assoc, ← sum_sub_distrib]
  exact (derivative_laplace hu z p).add (HasDerivAt.fun_sum fun i _ =>
    (R i).drift_deriv hu (hp i))

lemma Flow.tangential (h : Flow F R u) (hf : F.Finite) (hc : InteriorPoint F c)
    (hz : 0 < z.1) (hx : z.2 ∈ region F) (hp : Tangent F z.2 p) :
    D clock (D (spatial p) u) z = generator R (D (spatial p) u) z - interaction R u z p := by
  rw [commute h.smooth clock]
  refine (at_zero (smoothD h.smooth clock) z (spatial p)).unique
    ((derivative_generator h.smooth (fun i => (h.regular i).tangent hf hx hc hp)).congr_of_eventuallyEq ?_)
  filter_upwards [hp.along hf hx] with t ht
  exact h.boundary hf hc (by simpa [spatial] using hz) ht

lemma generator_at_max (R : ι → Factor V)
    (hu : ContDiff ℝ ∞ u) (hm : ∀ v, IsLocalMax (fun t : ℝ => u (z + t • spatial v)) 0) :
    generator R u z ≤ 0 :=
  add_nonpos (sum_nonpos fun _ _ => (spatial_max hu _ _ (hm _)).2)
    (sum_nonpos fun i _ => (R i).drift_at_max hu hm)
end
end PolarHeat.PDE
