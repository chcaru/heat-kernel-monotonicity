/-
The three nearest lifts persist along the whole edge near its foot.
-/
import PolarHeat.SphereThreeRate
import PolarHeat.Ray

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

def forkPath (R : ι → Factor V) (i j k : ι) (u : ℝ) : V :=
  (1-u) • axis R i + u • axis R j + u • axis R k

omit [Fintype ι] in
lemma fork_line (R : ι → Factor V) (i j k : ι) (u : ℝ) :
    forkPath R i j k u = tip R i j k + (u-1/3) • along R i j k := by
  unfold forkPath tip along
  module

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem Fork.near_three (h : Fork R L i j k) (p : Periods R L Q) (hL : L = allowed R L) :
    ∀ᶠ u in 𝓝 (1/3:ℝ), ∀ c, Nearest L (forkPath R i j k u) c ↔
      c = 0 ∨ c = axis R i + axis R j ∨ c = axis R i + axis R k := by
  have ht : Tendsto (fun u : ℝ => u-1/3) (𝓝 (1/3)) (𝓝 0) := by
    simpa using! (continuous_id.sub continuous_const : Continuous (fun u : ℝ => u-1/3)).tendsto (1/3)
  have hs := tangent_stability (fun c hc => (real_inner_comm ..).trans (h.all_three p hL hc).1)
  filter_upwards [ht.eventually hs] with u hu c
  rw [fork_line,hu,(h.triple p hL).points]

end
end PolarHeat.Deck
