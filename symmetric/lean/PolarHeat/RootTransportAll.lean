/-
Removable walls in the B3 transport equation, including arbitrary intersections along the open star.
-/
import PolarHeat.RootTransportRegular
import PolarHeat.IncidentExtension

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

variable {i j : Fin 9} (h : Data (n := 2) r 2 0 1 f R L)

lemma sum_cont (hx : Star R x) : ContinuousAt (transportSum R) x := by
  unfold ContinuousAt transportSum
  refine tendsto_finsetSum _ fun i _ => ?_
  exact tendsto_const_nhds.mul ((regularG_cont (hx i)).tendsto.comp
    ((continuous_const.inner continuous_id).tendsto x))

variable [FiniteDimensional ℝ V]

lemma generic_often (c : CentralForm R L) (hx : Star R x) :
    ∃ᶠ z in 𝓝 x, Generic R z := by
  have he : ∀ᶠ z in 𝓝 x, Star R z := by
    unfold Star
    rw [eventually_all]
    exact fun i => (show Continuous (fun z => |⟪(R i).a,z⟫|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (hx i))
  apply ((Stratum.free_often c x 0).and_eventually he).mono
  intro z hz i
  exact ⟨abs_pos.mpr (hz.1 i (Stratum.mem_inc.mpr (Stratum.inc_zero (by simp)))),hz.2 i⟩

include h in
theorem Data.transport_all {D : Submodule ℤ V} (c : CentralForm R D)
    {A : V → ℝ} (ha : TransportInput R A) (hx : Star R x) :
    A x = 14*π^2/r + transportSum R x :=
  tendsto_nhds_unique_of_frequently_eq (ha.smooth x hx).continuousAt
    (continuousAt_const.add (sum_cont hx)) ((generic_often c hx).mono
      fun _ hy => h.transport_generic c.toSimple ha hy)

end
end PolarHeat.ClassicalType
