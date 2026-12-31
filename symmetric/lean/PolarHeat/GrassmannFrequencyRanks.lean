/-
Rank of each simultaneous frequency space, with both short and long generators explicitly included.
-/
import PolarHeat.GrassmannFrequencySpaces

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

theorem ranks (s : ℕ) (l : Root) : (Module.finrank ℝ (spaces s l) : ℝ) = (factors s l).m := by
  rcases l with p|⟨p,b⟩
  · rw [spaces,space,finrank_span_eq_card (short_frame s p.1).independent,Fintype.card_fin]
    rfl
  have hn : longVector s p.val.1 p.val.2 b ≠ 0 := by
    intro he
    have h := long_norm s p.property.ne b
    rw [he,norm_zero] at h
    norm_num at h
  rw [spaces,finrank_span_singleton hn,Nat.cast_one]
  rfl

variable {T : Submodule ℝ (odd s)} (ht : ∀ l, spaces s l ≤ T)
include ht

lemma mem_short (i : Fin 3) (a : Fin s) : shortVector i a ∈ T :=
  ht (.inl (i,0)) (space_mem (fun a : Fin s => shortVector i a) a)

lemma mem_long {i j : Fin 3} (h : i < j) (b : Bool) : longVector s i j b ∈ T :=
  ht (.inr (⟨(i,j),h⟩,b)) (Submodule.subset_span rfl)

lemma pairs {i j : Fin 3} (h : i < j) : cross s i j ∈ T ∧ cross s j i ∈ T := by
  have hp : cross s i j + cross s j i ∈ T := mem_long ht h false
  have hn : cross s i j - cross s j i ∈ T := mem_long ht h true
  constructor
  · have he : (2:ℝ) • cross s i j = (cross s i j + cross s j i) +
        (cross s i j - cross s j i) := by rw [two_smul];abel
    exact (Submodule.smul_mem_iff T two_ne_zero).mp (he.symm ▸ T.add_mem hp hn)
  have he : (2:ℝ) • cross s j i = (cross s i j + cross s j i) -
      (cross s i j - cross s j i) := by rw [two_smul];abel
  exact (Submodule.smul_mem_iff T two_ne_zero).mp (he.symm ▸ T.sub_mem hp hn)

end Flat

end
end PolarHeat.ThreePlane
