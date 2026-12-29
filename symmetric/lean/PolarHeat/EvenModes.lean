/-
Periodicity on the even lattice and the joint rank-three setup.
-/
import PolarHeat.ModeEquations
import PolarHeat.WeightedFunctional

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable [FiniteDimensional ℝ V] {a b c x y : V} {F G : V → ℝ}
    {u v w t i j k l r m s : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {f : Fin 3 → V} {L : Submodule ℤ V} {e M : ℝ}
    {T : (V → ℝ) →ₗ[ℝ] ℝ}


structure Setting (r m s : ℝ) (a b c : V) (R : ι → Factor V) (L : Submodule ℤ V) : Prop
    extends Polar r m s a b c R where
  pv : Periodic L (vector a b c)
  pq : Periodic L (minor a b c)
  pt : Periodic L (triple a b c)
  pp : Periodic L (product a b c)

omit [FiniteDimensional ℝ V] in
lemma odd (h : Chart (n := 2) r f) (x : V) (i : Fin 3) :
    product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) (x+f i) =
      - product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) x := by
  fin_cases i <;> simp +decide [product,spin,angle,inner_add_right,h.dual,mul_add,cos_add_pi]

omit [FiniteDimensional ℝ V] in
lemma period (h : Chart (n := 2) r f) :
    Periodic (even f) (product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2))) := by
  let F := product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2))
  intro x z hz
  suffices Function.Periodic F z from this.sub_eq x
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,j,rfl⟩ := hy
    intro x
    rw [← add_assoc]
    exact (odd h _ _).trans (by rw [odd h,neg_neg])
  | zero => exact fun _ => by simp
  | add _ _ _ _ hp hq => exact hp.add_period hq
  | smul n _ _ hp => exact hp.zsmul n

omit [FiniteDimensional ℝ V] in
lemma setting (h : Family (n := 2) r s 0 m f R) :
    Setting r m s (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) R (even f) := by
  have hp (i) : Periodic (even f) (fun x => Z (angle (rescale r (f i)) x)) := by
    have hv := wave_periods (L := even f) (v := rescale r (f i))
      (fun _ hz => h.cube_entry (even_le f hz) i)
    intro x z hz
    simpa only [Z,angle,Harmonic.wave,mul_assoc] using hv x z hz
  refine ⟨polar h,?_,?_,?_,period h.toChart⟩ <;> intro x z hz <;>
    simp only [vector,sig,minor,tau,triple,top,show ∀ i, Z (angle (rescale r (f i)) (x-z)) =
      Z (angle (rescale r (f i)) x) from fun i => hp i x z hz]
end
end PolarHeat.ClassicalType.Band
