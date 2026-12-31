/-
The signed row equations in a prescribed unweighted frame. The only tie restriction is supplied geometrically.
-/
import PolarHeat.SignedEdgeWeights

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace Signed
variable {n : ℕ} {b : Fin (n+1) → V} {s l M : ℝ}

theorem Pattern.family (g : ClassicalType.Chart ρ b) (h : System R) (t : Tie R)
    (d : Pattern (roots R) (rescale ρ ∘ b)) :
    ∃ M, ClassicalType.Family ρ (mult R (rescale ρ (b 0)))
      (mult R ((2:ℝ) • rescale ρ (b 0))) M b R := by
  obtain ⟨M,hm,f⟩ := d.weights h g.frame (reciprocal_span g)
  refine ⟨M,g,⟨d.rank,?_,?_⟩,h.nonneg _,h.nonneg _,hm,fun _ => f.formula⟩
  · intro hn
    exact (d.small hn).imp h.active.mpr h.active.mpr
  rintro rfl hl hs
  apply t hm (p:=rescale ρ ∘ b) (ρ:=ρ⁻¹)
  rw [← hl,← hs]
  exact f

end Signed
end
end PolarHeat.Dynkin
