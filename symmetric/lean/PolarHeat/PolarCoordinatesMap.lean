/-
Inject the entire regular eigenspace into the space of its finite orbit moments.
-/
import PolarHeat.PolarDefiniteness

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable [Fintype (group R)] (P : Family R L q)

/-- Test one eigenspace against its own finite list, retaining degeneracies. -/
def tests (b : Average L μ K) (p : CentralForm R L) (n : ι → ℕ) (t : ℝ) :
    eigenspace R L t →ₗ[ℂ] (Level R L q t → ℂ) where
  toFun F i := pair μ R n F.val (P.poly i.val)
  map_add' := by
    intro F G
    funext i
    change pair μ R n (F.val + G.val) (P.poly i.val) =
      pair μ R n F.val (P.poly i.val) + pair μ R n G.val (P.poly i.val)
    rw [pair_comm,b.pair_add (eigenspace_mem.mp (P.member p i.property.1)).cont
      (eigenspace_mem.mp F.property).cont (eigenspace_mem.mp G.property).cont,
      pair_comm (F := P.poly _),pair_comm (F := P.poly _)]
  map_smul' := by
    intro c F
    funext i
    change pair μ R n (c • F.val) (P.poly i.val) = c * pair μ R n F.val (P.poly i.val)
    rw [pair_comm,pair_scale,pair_comm]

variable [DiscreteTopology L] [IsZLattice ℝ L]
theorem injective_tests (b : Average L μ K) (p : CentralForm R L)
    (f : Dynkin.Oriented R q) (hn : Natural R n) (t : ℝ) :
    Function.Injective (b.tests P p n t) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro F h
  have hf := eigenspace_mem.mp F.property
  exact Subtype.ext (b.definite p hf (b.norm_zero p f hn P hf (fun i => congrFun h i)))

end Average

end
end PolarHeat.Harmonic
