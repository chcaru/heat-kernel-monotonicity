/-
The identity component of the pole stabilizer induces precisely the Weyl group on the flat.
-/
import PolarHeat.NormalizerWeyl
import PolarHeat.IntrinsicWeyl

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {U V A B : H →L[ℝ] H} {v w : T}

open Set Module Harmonic
variable {F : Submodule ℝ T} [FiniteDimensional ℝ T] (h : M.Flat F)

theorem represent_generator (i : M.Root F) :
    ∃ U ∈ M.fullK.component.carrier,
      ∀ a : F, M.action U a = (Harmonic.reflect (M.roots h i).a a:T) := by
  obtain ⟨z,hz,hn⟩ := M.unit_root i
  refine ⟨M.halfTurn h i z,M.fullK.path (M.K_path (M.rotation_mem h i z)) _,fun a => ?_⟩
  rw [M.reflects h i hz hn,Harmonic.reflect,M.mirror_weight h i]

theorem represent_weyl (k : Harmonic.group (M.roots h)) :
    ∃ U ∈ M.fullK.component.carrier, ∀ a : F, M.action U a = (k.val a:T) := by
  refine Harmonic.group.generate (R := M.roots h) (T := k.val)
    (P := fun W => ∃ U ∈ M.fullK.component.carrier,
    ∀ a : F, M.action U a = (W a:T)) ?_ ?_ k.property
  · exact ⟨1,M.fullK.component.one,fun a => M.action_one a⟩
  rintro i W _ ⟨U,hu,hk⟩
  obtain ⟨V,hv,hh⟩ := represent_generator h i
  refine ⟨V*U,M.fullK.component.mul hv hu,fun a => ?_⟩
  rw [M.fullK.component.act_mul hv hu,hk,hh]
  rfl

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

theorem normalizer_eq (g : F ≃ₗᵢ[ℝ] F) :
    g ∈ Harmonic.group (M.roots h) ↔
      ∃ U ∈ M.fullK.component.carrier, ∀ a : F, M.action U a = (g a:T) := by
  refine ⟨fun hg => represent_weyl h ⟨g,hg⟩,?_⟩
  rintro ⟨U,hu,he⟩
  have hm : U ∈ (M.fullK.component.normalizer F).carrier := by
    refine M.fullK.component.normal_of h hu ?_
    intro a ha
    rw [show M.action U a = _ from he ⟨a,ha⟩]
    exact (g _).property
  have ht : (Slice.pole M F).group.onFlat hm = g :=
    LinearIsometryEquiv.ext (fun x => Subtype.ext (he x))
  rw [← ht]
  exact (Slice.pole M F).weyl_normalizer h hm

end SymmetricPair
end
end PolarHeat
