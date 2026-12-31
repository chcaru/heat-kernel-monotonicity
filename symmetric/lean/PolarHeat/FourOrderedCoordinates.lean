/-
The four intercepts, orthonormal coordinates and closed ordered simplex, exactly as in Section 3.
-/
import PolarHeat.FourLengths

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Four ClassicalType
variable {b : Fin 4 → V} {a : Fin 4 → V} {P : V → Prop}

open Harmonic.Ordered

def turn (a b c d : ℝ) : Fin 4 → ℝ :=
  ![a,(b+c+d)/Real.sqrt 3,(b+c-2*d)/Real.sqrt 6,(b-c)/Real.sqrt 2]

theorem four_coordinates (h : Chart 1 b) :
    ∃ c : Coordinates 3 V, c.axes = ordered b ∧
      (∀ i, c.length i = 1/(2*sizes i)) ∧
      ∀ x, let a := fun i => ⟪b i,x⟫
           (∀ i, ⟪c.axis i,x⟫ = turn (a 0) (a 1) (a 2) (a 3) i) ∧
           (c.simplex x ↔ alcove (a 0) (a 1) (a 2) (a 3)) := by
  obtain ⟨c,he,hc⟩ := Chamber.normalize_frame h.quad.frame h.axes_span
  change c.axes = ordered b at he
  change ∀ i, c.length i = ‖ordered b 0‖ ^ 2 / (2 * ‖ordered b i‖) at hc
  have he' (i) : sizes i = c.side i := by rw [← sizes_eq h,← he,c.norm]
  refine ⟨c,he,fun i => by rw [hc,sizes_eq h,sizes_eq h];simp [sizes],fun x => ?_⟩
  constructor
  · intro i
    have hu : ⟪c.axis i,x⟫ = ⟪ordered b i,x⟫ / sizes i := by
      rw [← he,he',Coordinates.axes,real_inner_smul_left,mul_div_cancel_left₀ _ (c.side_pos i).ne']
    rw [hu]
    fin_cases i <;> simp [ordered,axes,sizes,turn,inner_add_left,inner_sub_left,real_inner_smul_left]
  rw [c.simplex_iff,he]
  simpa only [entry,rescale,inv_one,one_smul] using! (four_panel (x := x) h)
end
end PolarHeat.Enlarged
