/-
A two-sided admissible edge for degrees one, two and three with n ≥ 3d.
-/
import PolarHeat.CyclicSlack

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}
open Harmonic Spacing
namespace Frame
variable (h : Frame r e)
include h

variable (lo : coroots e ≤ L) (hi : L ≤ weights e)
include lo hi

theorem slack (hd : 3 * index e L ≤ n) (hij : i ≠ j) :
    ∀ᶠ u in 𝓝 (middlePoint n), InCell L (track e i j u) ∧
      ∀ s : Finset (Fin n), 0 < s.card → s.card < n → n / index e L ∣ s.card →
        (∑ k ∈ s, atIndex r e (track e i j u) k) < (s.card:ℝ)*(n-s.card)/(2*n) := by
  obtain ⟨hp,hu,hb⟩ := room h.rank
  have hc : Continuous (fun u : ℝ => n*u-1) := by fun_prop
  filter_upwards [(hc.tendsto _).eventually (Icc_mem_nhds hp hu),gt_mem_nhds hb]
    with u ht hm
  obtain ⟨ha,hf,-⟩ := h.along hij u ht.1 ht.2
  have hs := fun (s : Finset (Fin n)) (hp : 0 < s.card) (hn : s.card < n)
      (hh : n / index e L ∣ s.card) => strict_top hm hf hp
        (ceiling hp hn (h.index_dvd lo hi) hd hh)
  exact ⟨(h.cell_iff_subsets lo hi).mpr ⟨h.q_width ha,fun s a b c => (hs s a b c).le⟩,hs⟩

theorem wider_foot (hd : 3 * index e L ≤ n) (hij : i ≠ j) :
    Foot L (point e i j) (direction e j) := by
  have hc : Tendsto (fun s : ℝ => middlePoint n + s) (𝓝 0) (𝓝 (middlePoint n)) := by
    simpa using! ((continuous_const.add continuous_id :
      Continuous fun s : ℝ => middlePoint n+s).tendsto 0)
  filter_upwards [hc.eventually (h.slack lo hi hd hij),h.foot hij] with t ht hh F hF
  have ha := ht.1
  rw [through _ _ _ _ h.rank] at ha
  refine hh F fun z hz => hF z ((ha.nearest_iff (lo hz.1)).mpr ?_)
  exact ((cell_iff.mpr (fun _ hu => cell_iff.mp ha _ (lo hu))).nearest_iff hz.1).mp hz

end Frame
end
end PolarHeat.TypeA
