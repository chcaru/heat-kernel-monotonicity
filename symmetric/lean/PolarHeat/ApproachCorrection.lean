/-
Take the derivative on the ray by continuity from regular points. At the endpoint only the three varying terms are needed.
-/
import PolarHeat.ContractedEdge

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff


variable (h : Data (n := 2) r 2 0 1 f R L)
include h

lemma Data.continuity {a : ℝ} (hp : 0 < a) (ha : a ≤ 1) :
    ContinuousAt (edgeSlope r f) (a • point f 1 2) := by
  apply Tendsto.div_const _ r
  apply continuous_along _ _ _ ((entry_continuous r f 0).tendsto _)
    ((entry_continuous r f 1).tendsto _) ((entry_continuous r f 2).tendsto _)
  all_goals
    obtain ⟨h₁,h₂,h₃⟩ := h.center a
    simp only [h₁,h₂,h₃,active]
    rw [abs_of_pos (by linarith only [hp])]
    constructor <;> linarith only [hp,ha]

lemma Data.coefficient :
    edgeSlope r f (point f 1 2) = Triple.coefficient / r := by
  have hh := h.center 1
  simp only [one_smul,one_mul] at hh
  rw [edgeSlope,hh.1,hh.2.1,hh.2.2,along,Triple.coefficient,
    show 2/3-(1/3:ℝ)=1/3 by norm_num, show 1/3+(1/3:ℝ)=2/3 by norm_num]
  ring

lemma Data.along_on_ray [FiniteDimensional ℝ V] (hs : Simple R) {A : V → ℝ}
    (ht : TransportInput R A) {a : ℝ} (hp : 0 < a) (ha : a < 1) :
    D (direction f 1 2) A (a • point f 1 2) = edgeSlope r f (a • point f 1 2) := by
  have hc := ((ht.smooth _ (h.center_star hs hp ha)).fderiv_right
    (m := 0) (by simp)).continuousAt
  have hd : ContinuousAt (D (direction f 1 2) A) (a • point f 1 2) :=
    hc.clm_apply continuousAt_const
  have hx := perturb (a • point f 1 2) (f 1)
  apply tendsto_nhds_unique (hd.tendsto.comp hx)
  refine ((h.continuity hp ha.le).tendsto.comp hx).congr' ?_
  exact (h.approach hp ha).mono fun _ he => (h.along_inside hs ht he).symm
end
end PolarHeat.ClassicalType
