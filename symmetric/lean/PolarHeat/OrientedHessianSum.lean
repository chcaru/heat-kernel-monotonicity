/-
The cross term as an unsigned multiplicity sum over the positive unit walls.
-/
import PolarHeat.OrientedLogHessian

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

namespace AtFace
variable (h : AtFace R γ q)
include h

theorem hessian_sum (d : V) :
    let g := fun x => log (F R γ q x)
    shift R q d =
      ∑ i ∈ univ.filter (fun i => ⟪γ i,q⟫ = 1),
        (R i).m * fderiv ℝ (fderiv ℝ g) q (γ i) d := by
  intro g
  rw [h.shifted]
  exact sum_congr rfl fun i _ => congrArg ((R i).m * ·) (h.hessian (γ i) d).2.deriv

theorem incident (ht : ∀ i, ⟪γ i,q⟫ = 0 ∨ ⟪γ i,q⟫ = 1 → ⟪γ i,d⟫ = 0) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i, (⟪γ i,q⟫ = 0 ∨ ⟪γ i,q⟫ = 1 →
      ⟪γ i,q+s • d⟫ = ⟪γ i,q⟫) ∧ (0 < ⟪γ i,q⟫ ∧ ⟪γ i,q⟫ < 1 →
        0 < ⟪γ i,q+s • d⟫ ∧ ⟪γ i,q+s • d⟫ < 1) := by
  filter_upwards [(translated q d).eventually (ordinary_near R q),
    (translated q d).eventually h.near] with s hs hx
  intro i
  constructor
  · intro hi
    rw [inner_add_right,real_inner_smul_right,ht _ hi,mul_zero,add_zero]
  intro hi
  have hu := hs i (by rw [h.regular]; exact mem_filter.mpr ⟨mem_univ _,hi⟩)
  rwa [← h.signed,abs_of_pos (hx i hi.1.ne')] at hu

end AtFace

end Chamber
end
end PolarHeat.Stratum
