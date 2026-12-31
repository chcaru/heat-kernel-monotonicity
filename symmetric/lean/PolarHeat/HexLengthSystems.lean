/-
Both length systems in the G₂ display, including the closed alcove and both lattice indices.
-/
import PolarHeat.HexShortRotation

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

theorem hex_panel (h : HexFrame r u v) :
    x ∈ region (panels ![u,v]) ↔
      ⟪rescale r u,x⟫ ≤ 1/2 ∧ 3 * ⟪rescale (3*r) v,x⟫ ≤ ⟪rescale r u,x⟫ ∧
      0 ≤ ⟪rescale (3*r) v,x⟫ := by
  have hr := h.pos
  simp [region,panels,Mirror.Holds,Mirror.cut,inner_sub_left,h.first]
  simp only [rescale,real_inner_smul_left]
  field_simp
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  rintro ⟨ha,hb,hc⟩
  exact ⟨by linarith,by linarith,by linarith⟩

theorem hex_long (h : HexFrame r u v) (hs : space ![u,v] = ⊤) :
    let A := rescale r u
    let B := rescale (3*r) v
    triangle A ((3:ℝ) • B) (4/r) ∧ periods A ((3:ℝ) • B) = hex u v ∧
    (∀ L, coweightTest L A ((3:ℝ) • B) ↔ L ≤ hex (thirdAxis v) u) ∧
    hex u v ≤ hex (thirdAxis v) u ∧
    Nat.card (hex (thirdAxis v) u ⧸ (hex u v).comap (hex (thirdAxis v) u).subtype) = 3 := by
  dsimp only
  rw [third_scaled]
  exact ⟨lengths h,period_set h,fun _ => coweight h hs,index_three h⟩
end
end PolarHeat.Enlarged
