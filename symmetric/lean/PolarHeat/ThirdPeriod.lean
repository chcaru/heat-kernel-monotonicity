/-
The coweight overgroup is obtained by adding exactly one third of the long axis.
-/
import PolarHeat.ThreeCosets
import PolarHeat.TypeAPeriod

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

lemma generator_pair {a : V} {k m : ℤ}
    (ha : ⟪a,u⟫ = k) (hb : ⟪a,v⟫ = 2*(m:ℝ) - k) : integerOn (hex u v) a := by
  intro z hz
  refine TypeA.integral_span ?_ hz
  rintro _ (rfl|hy)
  · exact ⟨k,ha⟩
  rw [Set.mem_singleton_iff.mp hy,real_inner_smul_right,inner_add_right,ha,hb]
  exact ⟨m,by ring⟩

theorem index_three (h : HexFrame r u v) :
    (hex u v) ≤ (hex (thirdAxis v) u) ∧
    Nat.card (hex (thirdAxis v) u ⧸ (hex u v).comap (hex (thirdAxis v) u).subtype) = 3 := by
  refine ⟨by rw [hex_saturation];exact le_sup_left,triple_card (hex_saturation u v) ?_ ?_⟩
  · obtain ⟨hu,hw⟩ := in_hex u v
    convert! (hex u v).sub_mem ((hex u v).add_mem hw hw) hu using 1
    rw [← Int.cast_smul_eq_zsmul ℝ,Int.cast_ofNat,thirdAxis]
    module
  intro he
  obtain ⟨hu,hw,hx,hy⟩ := h.dual
  let a := rescale r u - rescale (3*r) v
  have hp : integerOn (hex u v) a := generator_pair (k := 1) (m := 0)
    (by simp [a,inner_sub_left,hu,hx]) (by norm_num [a,inner_sub_left,hw,hy])
  obtain ⟨k,hk⟩ := hp _ he
  rw [thirdAxis,real_inner_smul_right] at hk
  simp only [a,inner_sub_left,hw,hy] at hk
  have hc : 3*k = (-1:ℤ) := by exact_mod_cast (show 3 * (k:ℝ) = -1 by linarith)
  omega
end
end PolarHeat.Enlarged
