/-
The action on the flat has finite image because it preserves a full lattice.
-/
import PolarHeat.FlatNormalizer
import PolarHeat.FlatPeriods
import PolarHeat.FlatNecessity

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

variable {M}
namespace Isotropy
variable (G : M.Isotropy)

variable [FiniteDimensional ℝ T] {F : Submodule ℝ T} (h : M.Flat F)

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]
include h

omit [IsZLattice ℝ (M.periods h)] in
theorem finite_period (x : F) (hx : x ∈ M.periods h) :
    ((fun U => M.action U x) '' (G.normalizer F).carrier).Finite := by
  let N := G.normalizer F
  have ha (u : N.carrier) : M.action u.val x ∈ F := G.normal_map u.2 x.2
  let f : N.carrier → F := fun u => ⟨M.action u.val x,ha u⟩
  have hf (u : N.carrier) : f u ∈ M.periods h := by
    have hu := N.subset u.2
    rw [M.period_iff]
    change M.point (M.action u.val x) = M.o
    rw [M.point_action hu,(M.period_iff h x).mp hx,hu.2]
  let g : N.carrier → M.periods h := fun u => ⟨f u,hf u⟩
  have hg : Continuous g :=
    (((M.continuous_action x).comp continuous_subtype_val).subtype_mk ha).subtype_mk hf
  haveI := isCompact_iff_compactSpace.mp N.compact
  exact ((isCompact_range hg).finite_of_discrete.image
    (fun v : M.periods h => (v.val:T))).subset (by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨g ⟨u,hu⟩,mem_range_self _,rfl⟩)

def restriction (F : Submodule ℝ T) (U : H →L[ℝ] H) : F →ₗ[ℝ] T :=
  (M.action U).toLinearMap.comp F.subtype

theorem finite_action :
    ((restriction (M := M) F) '' (G.normalizer F).carrier).Finite := by
  let B := Module.finBasis ℤ (M.periods h)
  let b := B.ofZLatticeBasis ℝ (M.periods h)
  let f := fun g : F →ₗ[ℝ] T => fun i => g (b i)
  have hi : Function.Injective f := fun _ _ he => b.ext fun i => congrFun he i
  apply Set.Finite.of_finite_image (f := f) _ hi.injOn
  have hn (i) : b i ∈ M.periods h := by
    rw [show b i = (B i).val from B.ofZLatticeBasis_apply _ _ _]
    exact (B i).property
  apply (Set.Finite.pi' (fun i => G.finite_period h _ (hn i))).subset
  rintro _ ⟨_,⟨U,hu,rfl⟩,rfl⟩ i
  exact ⟨U,hu,rfl⟩
end Isotropy
end SymmetricPair
end
end PolarHeat
