/-
The multiplicity in unfolding the one-sided weight is the number of distinct incident images.
-/
import PolarHeat.WholePartition

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff

open Harmonic
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}
    {A T : V ≃ₗᵢ[ℝ] V} {u w z : V} {s : ℝ}

open MeasureTheory
variable [MeasurableSpace V] [BorelSpace V] {f : V → ℝ}
    [Finite (stabilizer R q)]

theorem sector_integral (h : StarFlow R G) (e : Line R q d)
    (hf : ∀ A : stabilizer R q, ∀ x, f (A.val x) = f x)
    (hi : Integrable (fun x => W R q x * f x)) :
    (∫ x, whole R q x * f x) = #(images R q) * (∫ x, W R q x * f x) := by
  let F := fun x => W R q x * f x
  let A := fun y => (witness R q y).val.symm
  have he (x) : whole R q x * f x = ∑ y ∈ images R q, F (A y x) := by
    rw [← sectors h e x,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    exact congrArg (W R q (A i x) * ·) (hf (witness R q i)⁻¹ x).symm
  have hm (y) : MeasurableEmbedding (A y) := (A y).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hh (y) : Integrable (fun x => F (A y x)) :=
    ((A y).measurePreserving.integrable_comp_emb (hm y)).mpr hi
  rw [funext he,integral_finsetSum _ (fun y _ => hh y)]
  have hc (y) : (∫ x, F (A y x)) = ∫ x, F x :=
    (A y).measurePreserving.integral_comp (hm y) _
  simp only [hc,sum_const,nsmul_eq_mul]
  rfl

end
end PolarHeat.Stratum
