/-
The normalized integral in the paper has the same two terms as the heat value with a differentiated relative error.
-/
import PolarHeat.WholeHeatLimits
import PolarHeat.RelativeFaceError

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

namespace LocalData
variable (m : LocalData R G q d) {r : ℝ}

theorem relative_error (h : AffineHeat R G q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      RelativeError (fun t s => P R q d t s * m.a.U G t (s • d))
        (fun t s => P R q d t s * m.full t (ε*t) s) := by
  filter_upwards [m.initial_expansion,m.small_center,Ioo_mem_nhdsGT one_pos] with ε ha hk hε
  obtain ⟨j⟩ := m.flow.interior _ (m.line.interior (sub_pos.mpr hε.2) (sub_lt_self _ hε.1))
  have hm := mass_pos m.flow q (Finset.Subset.refl _)
  let c := (mass R q (incident R q))⁻¹
  have he := (ha j).const_mul c
  have ht := (m.terminal_expansion j hε.1 hε.2 hk.1).const_mul c
  refine Expansion.relative (he.congr ?_ EventuallyEq.rfl EventuallyEq.rfl)
    (ht.congr ?_ EventuallyEq.rfl EventuallyEq.rfl)
    (mul_pos (inv_pos.mpr hm) (m.zeroTerm_pos j hε.1 hε.2 hk.2))
  · filter_upwards [tendsto_snd.eventually m.cutoff_on_line] with z hz
    rw [initial,start,hz]
    unfold c
    field_simp
  filter_upwards [atStart_pos] with z hz
  rw [m.full_eq h (mul_pos hε.1 hz) (mul_lt_of_lt_one_left hz hε.2),terminal]
  unfold c
  ring

end LocalData

end
end PolarHeat.Stratum
