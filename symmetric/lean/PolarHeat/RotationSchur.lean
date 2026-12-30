/-
An intertwiner from an irreducible representation to lower dimension vanishes.
-/
import PolarHeat.RotationMixed

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

open InnerProductSpace Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Orbit
variable (p : Orbit V)

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (q : Orbit Z)

variable [FiniteDimensional ℝ Z]

theorem lower (hn : finrank ℝ Z < finrank ℝ V) (v : V) : p.mixed q v = 0 := by
  let L := (p.mixed q).toLinearMap
  have he : ∀ g, ∀ x ∈ LinearMap.ker L, p.act g x ∈ LinearMap.ker L := by
    intro g x hx
    have hh : p.mixed q x = 0 := LinearMap.mem_ker.mp hx
    apply LinearMap.mem_ker.mpr
    change p.mixed q (p.act g x) = 0
    rw [← p.intertwine,hh,map_zero]
  rcases p.irreducible _ he with h|h
  · exact False.elim (hn.not_ge (LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp h)))
  · exact LinearMap.mem_ker.mp (show v ∈ LinearMap.ker L from h.symm ▸ Submodule.mem_top)

theorem orthogonal (hn : finrank ℝ Z < finrank ℝ V) (v : V) (w : Z) :
    ∫ g, ⟪p.f g,v⟫ * ⟪q.f g,w⟫ ∂probability = 0 := by
  have hc : Continuous (fun h => ⟪p.f h,v⟫ • q.f h) :=
    (p.cont.inner (𝕜 := ℝ) (continuous_const (y := v))).smul q.cont
  have he := integral_inner (𝕜 := ℝ) (integrable hc) w
  rw [← mixed_apply,p.lower q hn, inner_zero_right] at he
  simpa only [real_inner_smul_right,real_inner_comm w] using he

end Orbit

end
end PolarHeat.Grassmann
