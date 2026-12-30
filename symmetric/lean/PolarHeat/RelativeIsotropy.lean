/-
The relative isotropy of a product fixes common commuting directions. The exponential preserves these pairings.
-/
import PolarHeat.SincDifferential

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

theorem relative_K {a b c : T} (he : M.point c = M.travel a (M.point b)) :
    star (M.travel c) * (M.travel a * M.travel b) ∈ M.K := by
  refine ⟨M.mul (M.inv (M.travel_mem _)) (M.mul (M.travel_mem _) (M.travel_mem _)),?_⟩
  rw [mul_apply_eq_comp,show (M.travel a * M.travel b) M.o = M.point c from he.symm,
    point,← mul_apply_eq_comp,(M.unitary (M.travel_mem _)).2]
  rfl

theorem relative_fix {a b c : T} (he : M.point c = M.travel a (M.point b))
    (ha : Commute (M.P a) (M.P w)) (hb : Commute (M.P b) (M.P w))
    (hc : Commute (M.P c) (M.P w)) :
    M.action (star (M.travel c) * (M.travel a * M.travel b)) w = w := by
  have hi := M.relative_K he
  have hd : Commute (star (M.travel c) * (M.travel a * M.travel b)) (M.P w) := by
    rw [← M.travel_neg]
    exact (M.travel_commute (v := -c) (by rw [map_neg];exact hc.neg_left)).mul_left
      ((M.travel_commute ha).mul_left (M.travel_commute hb))
  apply M.inj
  rw [M.P_action hi,hd.eq,mul_assoc,(M.unitary hi.1).1,mul_one]

variable [FiniteDimensional ℝ T]

theorem tangent_inner (hc : Commute (M.P v) (M.P w)) {z b : T}
    (he : fderiv ℝ M.point v z = M.travel v (M.P b M.o)) :
    ⟪w,z⟫ = ⟪w,b⟫ := by
  obtain ⟨F,hv,h⟩ := M.flat_through v
  letI := @Fintype.ofFinite (M.Root F) (M.root_finite h)
  let a : F := ⟨v,hv⟩
  have hi : Function.Injective (M.travel v) :=
    Function.LeftInverse.injective (g := fun y => star (M.travel v) y)
      (fun y => by dsimp only; rw [← mul_apply_eq_comp,(M.unitary (M.travel_mem v)).2];rfl)
  have hw : M.jacobi h a w = w :=
    M.faithful (hi ((M.d_point h a w).symm.trans (M.d_commuting hc)))
  have hz : M.jacobi h a z = b := M.faithful (hi ((M.d_point h a z).symm.trans he))
  calc
    _ = ⟪M.jacobi h a w,z⟫ := by rw [hw]
    _ = ⟪w,M.jacobi h a z⟫ := by
      simp only [M.jacobi_apply,inner_add_left,inner_add_right,sum_inner,inner_sum,
        real_inner_smul_left,real_inner_smul_right,Submodule.inner_starProjection_left_eq_right]
    _ = _ := by rw [hz]

end SymmetricPair
end
end PolarHeat
