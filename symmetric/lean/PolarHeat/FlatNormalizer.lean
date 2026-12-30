/-
The normalizer of a maximal flat and its linear orthogonal action.
-/
import PolarHeat.IsotropyMaximum
import PolarHeat.PolarConjugation
import PolarHeat.CommutingJacobi
import PolarHeat.FiniteProjection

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

variable [FiniteDimensional ℝ T]

def normalizer (F : Submodule ℝ T) : M.Isotropy where
  carrier := {U | U ∈ G.carrier ∧ (∀ a ∈ F, M.action U a ∈ F) ∧
    ∀ a ∈ F, M.action (star U) a ∈ F}
  subset := fun _ h => G.subset h.1
  compact := by
    apply G.compact.inter_right
    have hc : IsClosed {U | ∀ a ∈ F, M.action U a ∈ F} :=
      closed_all fun a => closed_all fun _ =>
        (F.closed_of_finiteDimensional).preimage (M.continuous_action a)
    exact hc.inter (hc.preimage continuous_star)
  one := ⟨G.one,by simp [M.action_one],by simp [M.action_one]⟩
  mul := by
    rintro U V ⟨hu,ha,hb⟩ ⟨hv,hc,hd⟩
    exact ⟨G.mul hu hv,fun a h => by rw [G.act_mul hu hv]; exact ha _ (hc _ h),
      fun a h => by rw [star_mul,G.act_mul (G.inv hv) (G.inv hu)]; exact hd _ (hb _ h)⟩
  inv := by
    rintro U ⟨hu,ha,hb⟩
    exact ⟨G.inv hu,hb,by rwa [star_star]⟩

variable {F : Submodule ℝ T}

lemma normal_sub : (G.normalizer F).carrier ⊆ G.carrier := fun _ h => h.1

lemma normal_map (hu : U ∈ (G.normalizer F).carrier) (hv : v ∈ F) :
    M.action U v ∈ F := hu.2.1 v hv

lemma normal_of (h : M.Flat F) (hu : U ∈ G.carrier) (hf : ∀ a ∈ F, M.action U a ∈ F) :
    U ∈ (G.normalizer F).carrier := by
  refine ⟨hu,hf,fun a ha => h.central _ (fun b hb => ?_)⟩
  rw [← M.action_commute (G.subset hu),G.redo hu]
  exact h.abelian _ ha _ (hf b hb)

def onFlat (hu : U ∈ (G.normalizer F).carrier) : F ≃ₗᵢ[ℝ] F where
  toFun v := ⟨M.action U v,G.normal_map hu v.2⟩
  invFun v := ⟨M.action (star U) v,G.normal_map ((G.normalizer F).inv hu) v.2⟩
  map_add' a b := Subtype.ext (map_add (M.action U) (a:T) (b:T))
  map_smul' r a := Subtype.ext (map_smul (M.action U) r (a:T))
  left_inv a := Subtype.ext (G.undo hu.1 a)
  right_inv a := Subtype.ext (G.redo hu.1 a)
  norm_map' a := M.action_norm (G.subset hu.1) a
end Isotropy
end SymmetricPair
end
end PolarHeat
