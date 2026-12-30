/-
All translates by the integer span of the coroots preserve the based radial homotopy class.
-/
import PolarHeat.WallHomotopy

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

open Set Function
open scoped unitInterval
variable [CompactSpace X] {v w z : T}

variable [FiniteDimensional ℝ T]

def nullPeriods (q : M.Orbit X) (F : Submodule ℝ T) : Submodule ℤ F :=
  AddSubgroup.toIntSubmodule {
    carrier := {v | ∀ w : F, q.Related ((w-v : F):T) w}
    zero_mem' := fun w => by rw [sub_zero]; exact Related.refl _ _
    add_mem' := by
      intro v z hv hz w
      rw [← sub_sub]
      exact (hz (w-v)).trans (hv w)
    neg_mem' := by
      intro v hv w
      rw [sub_neg_eq_add]
      have he := hv (w+v)
      rw [add_sub_cancel_right] at he
      exact he.symm }

include h in
theorem null_of_one (v w : F) (he : q.Related ((w-v : F):T) w) :
    v ∈ q.nullPeriods F := by
  have hv : (w-v)-w ∈ M.periods h :=
    (M.period_diff h _ _).mpr (by rw [← q.image,← q.image,he.same])
  rw [sub_right_comm,sub_self,zero_sub,Submodule.neg_mem_iff] at hv
  exact fun a => q.related_family
    (F.subtypeL.continuous.comp (continuous_id.sub continuous_const))
    F.subtypeL.continuous (fun b => q.inj (by rw [q.image,q.image]; exact M.period_shift h b v hv))
    w he a

theorem coroot_null : corootSpan (M.roots h) ≤ q.nullPeriods F := by
  rw [coroot_le]
  intro i
  let a := Deck.axis (M.roots h) i
  have he : corootOf (M.roots h i).a = a+a := by
    rw [← two_smul ℝ,corootOf]
    unfold a Deck.axis
    rw [smul_smul,div_eq_mul_inv]
  rw [he]
  apply q.null_of_one h _ a
  rw [← sub_sub,sub_self,zero_sub,Submodule.coe_neg]
  exact q.reversed_path h i

end Orbit
end SymmetricPair
end
end PolarHeat
