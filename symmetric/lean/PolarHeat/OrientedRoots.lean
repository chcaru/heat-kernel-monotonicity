/-
The eighth-turn change of axes interchanges B₂ and C₂, with both length classes tracked.
-/
import PolarHeat.DiagonalLattices

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open ClassicalType
variable {a : Fin 2 → V}

theorem oriented_roots (a : Fin 2 → V) (r : ℝ) (g : V → ℝ) (hg : Function.Even g) :
    let b := rescale r ∘ a
    let c := rescale (2*r) ∘ diagonal a
    let d := rescale (r/2) ∘ halfDiagonal a
    g (b 0) + g (b 1) = pair g (c 0) (c 1) ∧
    pair g (b 0) (b 1) = g ((2:ℝ) • c 0) + g ((2:ℝ) • c 1) ∧
    g ((2:ℝ) • b 0) + g ((2:ℝ) • b 1) = pair g (d 0) (d 1) ∧
    pair g (b 0) (b 1) = g (d 0) + g (d 1) := by
  intro b c d
  have ha : c 0 = (1/2:ℝ) • (b 0+b 1) := by
    simp [b,c,diagonal,rescale];module
  have hb : c 1 = (1/2:ℝ) • (b 1-b 0) := by
    simp [b,c,diagonal,rescale];module
  have hc : d 0 = b 0+b 1 := by
    simp [b,d,halfDiagonal,diagonal,rescale];module
  have hd : d 1 = b 1-b 0 := by
    simp [b,d,halfDiagonal,diagonal,rescale];module
  unfold pair
  rw [show c 0-c 1 = b 0 by rw [ha,hb];module,show c 0+c 1 = b 1 by rw [ha,hb];module,
    show d 0-d 1 = (2:ℝ) • b 0 by rw [hc,hd];module,
    show d 0+d 1 = (2:ℝ) • b 1 by rw [hc,hd];module,
    show (2:ℝ) • c 0 = d 0 by rw [ha,hc];module,show (2:ℝ) • c 1 = d 1 by rw [hb,hd];module,
    hc,hd,← neg_sub (b 0) (b 1),hg,add_comm (g (b 0-b 1))]
  exact ⟨rfl,rfl,rfl,rfl⟩
end
end PolarHeat.Enlarged
