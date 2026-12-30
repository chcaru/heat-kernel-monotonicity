/-
Convert a coupled nearest-period calculation to an intrinsic distance.
-/
import PolarHeat.PairedTangent
import PolarHeat.SummandDistance
import PolarHeat.LockedCost

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

open Deck Module Submodule Real
variable {i j : M.Root F} {Q : Submodule ℤ F}
    (p : Periods (M.roots h) (M.periods h) Q)
    (hk : Lock (M.roots h) (M.periods h) i j)
    (d : IndependentPeriods (M.periods h) (block (M.roots h) i ⊔ block (M.roots h) j))
include p hk d

theorem locked_norm (hv : v ∈ M.tangentBlock h i) (hw : w ∈ M.tangentBlock h j)
    (hv' : ‖v‖ ≤ ‖axis (M.roots h) i‖) (hw' : ‖w‖ ≤ ‖axis (M.roots h) j‖) :
    dist q.o (q.exp (v+w))^2 = min (‖v‖^2+‖w‖^2)
      ((‖axis (M.roots h) i‖-‖v‖)^2+(‖axis (M.roots h) j‖-‖w‖)^2) := by
  obtain ⟨U,hu,a,ha,he⟩ := M.side_align h (M.block_partition h i) hv
  obtain ⟨V,ht,b,hb,hf⟩ := M.side_align h (M.block_partition h j) hw
  have ha' : ‖a‖ = ‖v‖ := by rw [← Submodule.norm_coe,← he,M.action_norm hu.1]
  have hb' : ‖b‖ = ‖w‖ := by rw [← Submodule.norm_coe,← hf,M.action_norm ht.1]
  have ha'' := M.block_distinct h (fun e => hk.different e.rev) hv
  have hb'' := M.block_distinct h hk.different (M.supported_mem ht hw)
  rw [← q.level (M.K_mul hu.1 ht.1),map_add,M.action_mul hu.1 ht.1,
    M.action_mul hu.1 ht.1,ht.2 v ha'',hu.2 _ hb'',he,hf,← ha',← hb']
  obtain ⟨z,hz,hg⟩ := (q.flats h).nearest (q.chart_base F) (a+b)
  change dist q.o (q.chart F (a+b))^2 = _
  rw [hg]
  exact hk.cost p d ha hb (ha'.trans_le hv') (hb'.trans_le hw') hz

end Orbit
end SymmetricPair
end
end PolarHeat
