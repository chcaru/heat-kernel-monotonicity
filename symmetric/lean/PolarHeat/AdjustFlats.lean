/-
Use the smaller stabilizer to bring a common flat back to the reference flat.
-/
import PolarHeat.FlatNormalizer
import PolarHeat.RegularCentralizer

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

include h in
theorem adjust (D : M.Isotropy) (hs : D.carrier ⊆ G.carrier)
    (hu : U ∈ G.carrier)
    (hr : ∀ W ∈ D.carrier, ∀ a ∈ F, ∀ b ∈ F, ∀ t,
      flow ⁅M.P (M.action W (M.action U b)),M.P a⁆ t ∈ D.carrier) :
    ∃ W ∈ D.carrier, W * U ∈ (G.normalizer F).carrier := by
  obtain ⟨v,hv,hc⟩ := M.regular h
  obtain ⟨W,hw,he⟩ := D.align v (M.action U v) (fun W hw => hr W hw v hv v hv)
  have hm := G.mul (hs hw) hu
  rw [← G.act_mul (hs hw) hu] at he
  have ha := (hc _).mp he
  refine ⟨W,hw,G.normal_of h hm (fun b hb => h.central _ (fun z hz => ?_))⟩
  have hh : M.action (star (W*U)) z ∈ F := (hc _).mp (by
    rw [← M.action_commute (G.subset hm),G.redo hm]
    exact h.abelian _ hz _ ha)
  have hj := (M.action_commute (G.subset hm)).mpr (h.abelian _ hb _ hh)
  rwa [G.redo hm] at hj

omit [FiniteDimensional ℝ T] in
theorem vector_flow (ha : A ∈ M.k) (hv : Commute A (M.P v))
    (hs : ∀ t, flow A t ∈ G.carrier) (t : ℝ) :
    flow A t ∈ (G.atVector v).carrier := by
  apply (G.stabilizer v).path _ t
  intro s
  refine ⟨hs s,M.inj ?_⟩
  rw [M.P_action (M.K_path ha s)]
  exact M.conj_fixed (M.path ha.1 s) (hv.smul_left s).exp_left
end Isotropy
end SymmetricPair
end
end PolarHeat
