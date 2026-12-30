/-
Refine the compact period lattice by doubling just the flat summand. All coroots remain periods.
-/
import PolarHeat.CorootMinimal

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

open Deck
namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

def doubled (R : ι → Factor V) (L : Submodule ℤ V) :=
  corootSpan R ⊔ (within L (curved R)ᗮ).map ((2:ℤ) • LinearMap.id)

omit [Fintype ι] in
lemma doubled_sub : doubled R L ≤ compactPeriods R L := by
  refine sup_le le_sup_left (le_trans ?_ le_sup_right)
  rintro _ ⟨x,hx,rfl⟩
  exact (within L (curved R)ᗮ).smul_mem (2 : ℤ) hx

omit [Fintype ι] in
lemma contains_double {x : V} (h : x ∈ compactPeriods R L) :
    (2:ℝ) • x ∈ doubled R L := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  rw [smul_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · simpa only [two_smul] using (corootSpan R).add_mem ha ha
  exact ⟨b,hb,by simp [two_smul]⟩

end Bisector
end
end PolarHeat
