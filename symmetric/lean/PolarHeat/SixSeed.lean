/-
The frame from the doubled B system supplies the rotational data, without choosing a Lie algebra model.
-/
import PolarHeat.RotationSeed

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

namespace ShortSix
variable {M} {f : Fin 3 → Fin 2 → T} (d : M.ShortSix X r f)
include d

variable [FiniteDimensional ℝ T]

lemma start : M.RotationSeed (fun x : Fin 3 × Fin 2 => f x.1 x.2) (0,0) (0,1)
    (M.gen (X 0) (f 0 1)) := by
  refine ⟨by decide,?_,?_,M.gen_mem ..,d.spin_orthogonal _ (by decide : (1:Fin 2) ≠ 0),
    ?_,?_,d.generator_twice _ (by decide : (0:Fin 2) ≠ 1)⟩
  · exact fun i => norm_ne_zero_iff.mp (d.norm_ne i.1 i.2)
  · rintro ⟨i,t⟩ ⟨j,p⟩ ⟨k,c⟩
    exact d.rotation i j k t p c
  · rintro ⟨i,t⟩ h
    by_cases g : 0 = i
    · subst i
      have ht : t = 1 := by fin_cases t <;> simp_all
      subst t
      change M.spin (X 0) (f 0 1) (M.spin (X 0) (f 0 1) (f 0 1)) = - f 0 1
      rw [d.spin_self,map_neg,d.spin_axis]
    exact d.across_self g _ (d.mem i t)
  · rintro ⟨i,t⟩ h g
    apply d.generator_comm
    intro e;change 0 = i at e;subst i
    fin_cases t <;> simp_all

end ShortSix

end SymmetricPair
end
end PolarHeat
