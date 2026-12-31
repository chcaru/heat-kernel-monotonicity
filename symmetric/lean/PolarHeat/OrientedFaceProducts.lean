/-
The two products in the positive-root version of Lemma 11.1.
-/
import PolarHeat.OrientedWalls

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

namespace Chamber

variable {γ : ι → V}

def F (R : ι → Factor V) (γ : ι → V) (q x : V) :=
  ∏ i ∈ univ.filter (fun i => ⟪γ i,q⟫ ≠ 0), ⟪γ i,x⟫ ^ ((R i).m/2)

def A (R : ι → Factor V) (γ : ι → V) (q x : V) :=
  ∏ i ∈ univ.filter (fun i => 0 < ⟪γ i,q⟫ ∧ ⟪γ i,q⟫ < 1),
    (π * ⟪γ i,x⟫ / sin (π * ⟪γ i,x⟫)) ^ ((R i).m/2)

namespace AtFace
variable (h : AtFace R γ q)
include h

theorem first_product : faceF R q =ᶠ[𝓝 q] F R γ q := by
  filter_upwards [h.near] with x hx
  rw [faceF,F,h.nonzero]
  refine prod_congr rfl fun i hi => ?_
  rw [← h.signed,abs_of_pos (hx i (mem_filter.mp hi).2)]

theorem amplitude : faceAmp R q =ᶠ[𝓝 q] A R γ q := by
  filter_upwards [h.near] with x hx
  rw [faceAmp,A,h.regular]
  refine prod_congr rfl fun i hi => ?_
  rw [ratio,← h.signed,abs_of_pos (hx i (mem_filter.mp hi).2.1.ne')]

theorem smooth : 0 < F R γ q q ∧ ContDiffAt ℝ ∞ (F R γ q) q :=
  ⟨h.first_product.self_of_nhds ▸ (faceF_near R q).self_of_nhds.1,
    (faceF_smooth R q).congr_of_eventuallyEq h.first_product.symm⟩

end AtFace

end Chamber
end
end PolarHeat.Stratum
