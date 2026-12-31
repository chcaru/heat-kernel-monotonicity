/-
The long list is exactly D₄ on the turned axes and generates the indicated coroot lattice.
-/
import PolarHeat.InverseBlocks

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Four ClassicalType
variable {b : Fin 4 → V} {a : Fin 4 → V} {P : V → Prop}

theorem rotated_rows (b : Fin 4 → V) (r : ℝ) (g : V → ℝ) :
    let a := rescale r ∘ b
    let d := rescale (r/2) ∘ halfBlocks b
    long (a 0) (a 1) (a 2) (a 3) g = short (d 0) (d 1) (d 2) (d 3) g := by
  dsimp only [Function.comp_apply]
  nth_rw 1 2 3 4 [← round_trip b]
  change long (rescale r (halfBlocks b 0+halfBlocks b 1))
    (rescale r (halfBlocks b 0-halfBlocks b 1))
    (rescale r (halfBlocks b 2+halfBlocks b 3))
    (rescale r (halfBlocks b 2-halfBlocks b 3)) g = _
  rw [show r = 2 * (r/2) by ring] -- rescale both sides
  rw [show (2 * (r/2))/2 = r/2 by ring,scaled_plus,scaled_minus,scaled_plus,scaled_minus,
    switch_rows]

theorem four_long (h : Chart r b) :
    (longTest (rescale r ∘ b) (fun x => corootOf x ∈ L) ↔ half b ≤ L) ∧
    (longTest (rescale r ∘ b) (integerOn L) ↔ L ≤ half (halfBlocks b)) := by
  have he (P : V → Prop) : longTest (rescale r ∘ b) P ↔
      shortTest (rescale (r/2) ∘ halfBlocks b) P :=
    iff_of_eq (congrArg (· = 0) (rotated_rows b r (RootTest.miss P)))
  rw [he,he,four_short_lower (block_chart h),four_short_upper (block_chart h),
    grid_eq,round_trip]
  exact ⟨Iff.rfl,Iff.rfl⟩
end
end PolarHeat.Enlarged
