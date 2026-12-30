/-
A reflected orthogonal mate and a reversed transverse space force mixed multiplicity at most two.
-/
import PolarHeat.MixedRotationBracket

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

namespace StringStep
variable {M} (r : M.StringStep a b) (h : M.Flat F)
include r h

theorem mirror_bound [FiniteDimensional ℝ T] (he : ⟪a-b,a⟫ ≠ 0)
    (hc : c ≠ 0) (hp : M.Missing (a+c)) (hm : M.Missing (a-c))
    (hU : U ∈ M.K) (hr : ∀ z ∈ M.rootSpace b, M.action U z = -z)
    (hd : ∀ u ∈ M.rootSpace a, M.action U u ∈ M.rootSpace c)
    (hb : 0 < finrank ℝ (M.rootSpace b)) :
    finrank ℝ (M.rootSpace a) ≤ 2 := by
  by_contra! hn
  obtain ⟨u,hu,v,hv,w,hw,hu',hv',hw',h₁,h₂,h₃⟩ := orthogonal_triple _ hn
  obtain ⟨z,hz,hz'⟩ := root_vector _ hb
  have ht := M.mirror_commute r.left hc r.twice hp hm hU hr hd hu hv hu hw hz
  have hg := sub_eq_zero.mpr ht
  have ha := M.bracket_mem u v
  have hd' := M.bracket_mem u w
  rw [← M.ad_bracket ha hd'] at hg
  have hh := congrArg M.P hg
  rw [M.P_ad (M.k_bracket ha hd'),r.commutator h hu hv hw hu' h₁ h₂ h₃,Bracket.smul_left,
    ← M.P_ad (M.k_bracket (M.gen_mem ..) (M.gen_mem ..)),map_zero] at hh
  apply r.rotate h he hv hw hz hv' hw' hz' h₃
  apply M.inj
  rw [map_zero]
  exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr r.left))

end StringStep
end SymmetricPair
end
end PolarHeat
