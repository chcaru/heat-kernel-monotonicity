/-
Root-space dimension inequality from two interacting two-step strings and one transverse missing pair.
-/
import PolarHeat.FullRotationImage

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

variable [FiniteDimensional ℝ T]

theorem orthogonal_pair (W : Submodule ℝ T) (hd : 1 < finrank ℝ W) :
    ∃ u ∈ W, ∃ w ∈ W, u ≠ 0 ∧ w ≠ 0 ∧ ⟪u,w⟫ = 0 := by
  let E := stdOrthonormalBasis ℝ W
  let i : Fin (finrank ℝ W) := ⟨0,by omega⟩
  let j : Fin (finrank ℝ W) := ⟨1,hd⟩
  have ne : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  exact ⟨_,(E i).property,_,(E j).property,
    fun e => E.orthonormal.ne_zero i (Subtype.ext e),
    fun e => E.orthonormal.ne_zero j (Subtype.ext e),E.orthonormal.inner_eq_zero ne⟩

theorem root_vector (W : Submodule ℝ T) (hd : 0 < finrank ℝ W) :
    ∃ u ∈ W, u ≠ 0 := by
  haveI := Module.finrank_pos_iff.mp hd
  obtain ⟨z,hz⟩ := exists_ne (0:W)
  exact ⟨_,z.property,fun e => hz (Subtype.ext e)⟩

namespace StringStep
variable {M} (r : M.StringStep a b)
include r

theorem comparison (h : M.Flat F) (g : M.StringStep c (a-b))
    (he : ⟪c-(a-b),c⟫ ≠ 0) (hg : M.Missing ((a-b)+(a-b)))
    (hp : M.Missing (c+b)) (hn : M.Missing (c-b))
    (ra : 0 < finrank ℝ (M.rootSpace a)) (rb : 0 < finrank ℝ (M.rootSpace b))
    (rc : 1 < finrank ℝ (M.rootSpace c)) :
    finrank ℝ (M.rootSpace (a-b)) ≤ finrank ℝ (M.rootSpace a) := by
  obtain ⟨u,hu,hu'⟩ := root_vector _ ra
  obtain ⟨v,hv,hv'⟩ := root_vector _ rb
  obtain ⟨z,hz,w,hw,hz',hw',ho⟩ := orthogonal_pair _ rc
  have e := M.central_pair g.left hz hw g.twice
  have hd (y) (hy : y ∈ M.rootSpace b) : M.ad ⁅M.gen c z,M.gen c w⁆ y = 0 := by
    rw [M.ad_bracket (M.gen_mem ..) (M.gen_mem ..)]
    change M.spin c z (M.spin c w y) - M.spin c w (M.spin c z y) = 0
    rw [M.spin_vanish g.left r.right hw hy hp hn,M.spin_vanish g.left r.right hz hy hp hn,
      map_zero,map_zero,sub_zero]
  have hi := r.into hu hv
  have ht := g.rotate h he hz hw hi hz' hw' (r.nonzero h hu hv hu' hv') ho
  have hall := e.full h r.next hg hd hv (M.mem_sweep hu v) hi ht
  exact (finrank_mono hall).trans (M.sweep_rank ..)

end StringStep
end SymmetricPair
end
end PolarHeat
