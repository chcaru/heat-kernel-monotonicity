/-
The coordinate differential equation and uniqueness for the linear transvection flow.
-/
import PolarHeat.SphericalVariation

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Real Submodule
variable {D : Submodule ℝ T} {r : ℝ}

theorem path_unique {c : ℝ → H} {a : T}
    (h : ∀ t, HasDerivAt c (M.P a (c t)) t) (t : ℝ) :
    c t = M.travel (t • a) (c 0) := by
  let f := fun s => flow (M.P a) (-s) (c s)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hl : HasDerivAt (fun u => flow (M.P a) (-u))
        (-(flow (M.P a) (-s)*M.P a)) s := by
      simpa [Function.comp_def] using (tangent (M.P a) (-s)).scomp s (hasDerivAt_id' s).neg
    simpa only [mul_apply_eq_comp,_root_.neg_apply,neg_add_cancel,add_neg_cancel]
      using hl.clm_apply (h s)
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 0 t
  have ht : c 0 = flow (M.P a) (-t) (c t) := by simpa [f] using he
  rw [ht,M.travel_smul,← mul_apply_eq_comp,MatrixFlow.reverse]
  rfl

/-- A unit sphere path in height and tangent coordinates, with tangent
coordinates scaled by the radius. -/
structure Meridian (D : Submodule ℝ T) (r : ℝ) (a : T) (z : ℝ → ℝ) (y : ℝ → T) : Prop where
  axis : a ∈ D
  inPart : ∀ t, y t ∈ D
  interior : ∀ t, z t ∈ Set.Ioo (-1:ℝ) 1
  norm : ∀ t, ‖y t‖^2 = (1 - z t^2)*r^2
  height : ∀ t, HasDerivAt z (-(⟪a,y t⟫ / r^2)) t
  tangent : ∀ t, HasDerivAt y (z t • a) t

end SymmetricPair
end
end PolarHeat
