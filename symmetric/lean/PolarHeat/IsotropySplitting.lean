/-
Tangents of locally corrected arcs containing conjugated translations generate the full bracket directions.
-/
import PolarHeat.IsotropyGenerators
import PolarHeat.IsotropyBracket
import PolarHeat.MatrixTravel

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {U V A B : H →L[ℝ] H} {v w : T}

open Set
namespace Isotropy
variable (G : M.Isotropy)

theorem split {c : ℝ → H →L[ℝ] H} {z : ℝ → T}
    (hc : c 0 = 1) (hd : HasDerivAt c A 0)
    (hz : z 0 = 0) (hs : HasDerivAt z v 0)
    (hg : ∀ᶠ t in 𝓝 0, M.travel (z t) * c t ∈ G.carrier) :
    A ∈ G.generators ⊔ M.P.range := by
  have hj := M.P.hasFDerivAt.comp_hasDerivAt (0:ℝ) hs
  have he : HasDerivAt (fun t => M.travel (z t)) (M.P v) 0 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := H →L[ℝ] H)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hj (by simp [hz])
  have hu : HasDerivAt (fun t => M.travel (z t) * c t) (M.P v + A) 0 := by
    simpa [hc,hz,M.travel_zero] using! he.mul hd
  exact Submodule.mem_sup.mpr ⟨_,G.generates (by rw [hc,hz,M.travel_zero,one_mul]) hu hg,
    _,⟨-v,rfl⟩,by
      rw [map_neg,add_comm]
      exact neg_add_cancel_left (M.P v) A⟩

theorem contains_brackets (h : ∀ v w, M.travel v * M.P w * star (M.travel v) ∈
    G.generators ⊔ M.P.range) (v w : T) :
    ⁅M.P v,M.P w⁆ ∈ G.generators := by
  have hd : HasDerivAt (fun t => flow (M.P v) t * M.P w * flow (M.P v) (-t))
      ⁅M.P v,M.P w⁆ 0 := by
    simpa [Pi.mul_def,Ring.lie_def,sub_eq_add_neg] using
      ((init (M.P v)).mul_const (M.P w)).mul (neg_init (M.P v))
  have hb : ⁅M.P v,M.P w⁆ ∈ G.generators ⊔ M.P.range := by
    apply Representation.Full.tangent_mem hd
    intro t
    simpa only [M.travel_smul,M.inverse_flow (M.mem _)] using h (t • v) w
  obtain ⟨A,ha,_,⟨z,rfl⟩,he⟩ := Submodule.mem_sup.mp hb
  have hz : z = 0 := by
    apply M.faithful
    have h₀ := (M.bracket_mem v w).2
    rw [← he,add_apply,G.kills ha,zero_add] at h₀
    simp only [map_zero,zero_apply]
    exact h₀
  rwa [← he,hz,map_zero,add_zero]
end Isotropy
end SymmetricPair
end
end PolarHeat
