/-
Compute the full coweight lattice by integral pairings with the three displayed directions.
-/
import PolarHeat.ThirdPeriod

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

def coweightTest (L : Submodule ℤ V) (A B : V) : Prop :=
  integerOn L ((2:ℝ) • A) ∧ integerOn L (A-B) ∧ integerOn L (A+B)

lemma third_scaled (r : ℝ) (v : V) : (3:ℝ) • rescale (3*r) v = rescale r v := by
  unfold rescale
  module

theorem coweight (h : HexFrame r u v) (hs : space ![u,v] = ⊤) :
    coweightTest L (rescale r u) (rescale r v) ↔ L ≤ hex (thirdAxis v) u := by
  rw [← third_scaled r v]
  refine ⟨fun ha => hex_upper h hs ha.1 ha.2.1,fun ht => ?_⟩
  have hh {a : V} (ha : integerOn (hex (thirdAxis v) u) a) :
      integerOn L a := fun _ hx => ha _ (ht hx)
  obtain ⟨hu,hw,hx,hy⟩ := h.dual
  refine ⟨hh (generator_pair (k := 0) (m := 1) ?_ ?_),
    hh (generator_pair (k := -1) (m := 0) ?_ ?_),
    hh (generator_pair (k := 1) (m := 1) ?_ ?_)⟩ <;>
    norm_num [thirdAxis,real_inner_smul_right,inner_add_left,inner_sub_left,
      real_inner_smul_left,hu,hw,hx,hy]
end
end PolarHeat.Enlarged
