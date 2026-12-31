/-
The simple frequencies already span, so all 63 positive roots belong to their component.
-/
import PolarHeat.SevenRootGraph
import PolarHeat.ExceptionalCutSpan

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

open Deck
theorem connected (g : Diagram 1 a) : RootConnected (frequencies a) := by
  let B := block (frequencies a) (simpleIndex 3)
  have hb : B = ⊤ := by
    apply top_unique
    rw [← g.span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := B.smul_mem (period a) (simple_link g i).rev.mem
    rwa [simple_freq g,smul_inv_smul₀ (period_pos g).ne'] at h
  have he (i) : linked (frequencies a) (simpleIndex 3) i :=
    of_block (frequencies_ne g) (show (frequencies a i).a ∈ B by rw [hb];trivial)
  exact ⟨⟨simpleIndex 3⟩,(scaled_diagram g).full_span (restricted g),
    fun i j => (he i).rev.join (he j)⟩

end
end PolarHeat.Seven
