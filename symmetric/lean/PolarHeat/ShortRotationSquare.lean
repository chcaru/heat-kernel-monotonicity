/-
The angular speed on a transverse short-root space at equal multiplicities.
-/
import PolarHeat.RootStringAxis

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {X Y Z : F} (hr : 0 < r)
    (gap : ∀ v : F, 2*r < ‖v‖^2 → M.Missing v)
    (hx : ‖X‖^2 = r) (hy : ‖Y‖^2 = r)
    (hxy : ⟪X,Y⟫ = 0)

variable [FiniteDimensional ℝ T]

include hr gap hx hy hxy in
theorem axis_square (h : M.Flat F) (hv : v ∈ M.rootSpace Y) (hn : ‖v‖ = 1)
    (he : finrank ℝ (M.rootSpace (X+Y)) = finrank ℝ (M.rootSpace X))
    (hd : finrank ℝ (M.rootSpace (X-Y)) = finrank ℝ (M.rootSpace X))
    (hu : u ∈ M.rootSpace X) :
    M.spin Y v (M.spin Y v u) = -r • u := by
  have hp := M.axis_return hr gap hx hy hxy h hv hn he hu
  have hm := M.axis_return hr gap hx (Y := -Y) (by rwa [norm_neg]) (by rw [inner_neg_right,hxy,neg_zero])
    h (v := v) (by rwa [M.root_neg]) hn (by rwa [← sub_eq_add_neg]) hu
  rw [M.spin_flip,M.spin_flip,map_sub,map_neg] at hm
  rw [map_sub] at hp
  calc
    _ = (1/2:ℝ) • ((M.spin Y v (M.spin Y v u) - M.spin Y v (M.spin X u v)) +
      -(-M.spin Y v (M.spin Y v u) - M.spin Y v (M.spin X u v))) := by module
    _ = _ := by rw [hp,hm];module

end SymmetricPair
end
end PolarHeat
