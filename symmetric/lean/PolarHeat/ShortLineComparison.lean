/-
Rigidity of the composite of two mixed-line identifications of a short-root space.
-/
import PolarHeat.OrthogonalSpinProduct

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

theorem Centralizer.commutes_spin {M : SymmetricPair T H} (e : M.Centralizer F A)
    (hd : finrank ℝ (M.rootSpace a) = 1) (hu : u ∈ M.rootSpace a) (w : T) :
    M.ad A (M.spin a u w) = M.spin a u (M.ad A w) := by
  rw [e.with_spin,e.fixes_line hd hu]
  have he : M.spin a 0 w = 0 := by
    apply M.inj
    rw [M.P_spin,gen,map_zero,Bracket.zero_right,Bracket.zero_left]
  rw [he,zero_add]

theorem line_scalar [FiniteDimensional ℝ T] (h : M.Flat F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b)
    (hp : M.Missing (a+b)) (hm : M.Missing (a-b))
    (hd : finrank ℝ (M.rootSpace a) = 1) (he : finrank ℝ (M.rootSpace b) = 1)
    (hc : c ≠ 0) (hg : M.Missing (c+c)) (hn : 0 < finrank ℝ (M.rootSpace c))
    (hi : ∀ y ∈ M.rootSpace c, M.spin a u (M.spin b v y) ∈ M.rootSpace c) :
    ∃ t : ℝ, ∀ y ∈ M.rootSpace c, M.spin a u (M.spin b v y) = t • y := by
  refine M.plane_scalar (D := (M.spin a u).comp (M.spin b v)) h hc hg hi ?_
    (M.spin_product_symmetric ha hb hu hv hp hm) hn
  intro A e y
  simp only [ContinuousLinearMap.comp_apply,e.commutes_spin hd hu,e.commutes_spin he hv]

end SymmetricPair
end
end PolarHeat
