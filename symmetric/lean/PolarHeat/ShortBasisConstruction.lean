/-
An aligned short basis on all three axes, including the third pair.
-/
import PolarHeat.ShortBasisExtension
import PolarHeat.ThreeAxisTransfer
import PolarHeat.MixedLineOrient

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

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ThreeAxes
variable {M} (d : M.ThreeAxes X r s)
include d

theorem short_basis [FiniteDimensional ℝ T] :
    ∃ f : Fin 3 → Fin s → T, M.ShortBasis X r s f := by
  obtain ⟨f,hf,hg,hx⟩ := d.extend
  refine ⟨f,d,hf,hg,?_⟩
  intro i j hij
  by_cases hj : j = 0
  · subst j
    exact hx i hij
  obtain ⟨u,hu,hn,he⟩ := hx j hj
  by_cases hi : i = 0
  · subst i
    rw [add_comm (X 0)]
    refine ⟨-u,(M.rootSpace _).neg_mem hu,by rwa [norm_neg],fun a => ?_⟩
    rw [M.spin_negate,← he,(d.sum hj hu hn).reverse _ (hf 0 a),neg_neg]
  obtain ⟨v,hv,hm,hp⟩ := hx i hi
  obtain ⟨w,hw,hk,hr⟩ := d.transfer hij hi hj hv hm hu hn
  obtain ⟨z,hz,hl,hq⟩ := d.agree_plus hij hw hk
  exact ⟨_,hz,hl,fun a => by rw [hq _ (hf j a),← he a,hr _ (hf 0 a),hp]⟩

end ThreeAxes

end SymmetricPair
end
end PolarHeat
