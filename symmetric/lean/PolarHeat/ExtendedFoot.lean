/-
The two active periods persist throughout an open interval of the half-spin edge.
-/
import PolarHeat.SignedTrack

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

lemma Chart.extended_foot (h : Chart r f) (hn : 5 ≤ n) (hn' : Even (n+1))
    (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) :
    Foot (extension f) (point f j k) (direction f j k) := by
  apply foot_with ({j,k} : Finset _) (fun i => f 0 + f i) (fun _ => 1/3)
  · intros;norm_num
  · simp [he];norm_num
  · simp [he,point,direction];module
  filter_upwards [Ioo_mem_nhds (show -(1/3:ℝ) < 0 by norm_num) (show (0:ℝ) < 1/6 by norm_num)]
    with u hu
  rw [point,add_assoc,← add_smul]
  have ht : 1/3 + u ∈ Set.Ico (0:ℝ) (1/2) := by constructor <;> linarith [hu.1,hu.2]
  have hb := h.extended_edge hn hn' hj hk he ht
  have hc := h.edge_line hj hk he (u := 1/3 + u) ⟨ht.1,ht.2.le⟩
  refine ⟨hb,fun i hi => ?_⟩
  have hv := h.edge_period hj hk he hc (i := i) (by simpa using hi)
  exact (hb.nearest_iff (Submodule.mem_sup_left hv.1)).mpr ((hc.nearest_iff hv.1).mp hv)

end
end PolarHeat.ClassicalType
