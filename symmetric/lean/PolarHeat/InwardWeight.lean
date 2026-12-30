/-
On the closed inward sector the truncated product equals the full product, with no regularity exception.
-/
import PolarHeat.WholeConeWeight
import PolarHeat.ConeCell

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

def Inward (R : ι → Factor V) (q x : V) :=
  ∀ i ∈ walls R q, ⟪(R i).a,q⟫ * ⟪(R i).a,x⟫ ≤ 0

omit [FiniteDimensional ℝ V] in
lemma Inward.weight (e : Line R q d) (h : Inward R q x) : W R q x = whole R q x := by
  unfold W Stratum.weight whole
  refine prod_congr rfl fun i hi => ?_
  have he : side q (R i).a x = |⟪(R i).a,x⟫| := by
    unfold side
    split
    · rfl
    rename_i hn
    have hh := ((inc_cases e i).mp (mem_inc.mp hi)).resolve_left hn
    have hv := h i (mem_walls.mpr hh)
    rw [neg_mul,max_eq_left (neg_nonneg.mpr hv)]
    calc
      _ = |-(⟪(R i).a,q⟫ * ⟪(R i).a,x⟫)| := (abs_of_nonneg (neg_nonneg.mpr hv)).symm
      _ = _ := by rw [abs_neg,abs_mul,hh,one_mul]
  rw [he]

theorem inward_of_ne (h : StarFlow R G) (hx : W R q x ≠ 0) : Inward R q x := by
  intro i hi
  have ho := mem_walls.mp hi
  have hs := cone_side h hx (mem_inc.mpr (inc_wall ho))
  have hn := (abs_pos.mp (ho.symm ▸ one_pos))
  simp [side,hn,neg_mul] at hs
  exact hs.le

end
end PolarHeat.Stratum
