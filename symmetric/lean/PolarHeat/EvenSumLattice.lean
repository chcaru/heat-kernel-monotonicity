/-
The span of coordinate sums consists exactly of images of integer quadruples of even total.
-/
import PolarHeat.FlatCoordinateModels

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open ClassicalType
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {r : ℝ} {x y a b c : V}

omit [InnerProductSpace ℝ V] in
theorem parity (f : Fin 4 → V) (v : V) : v ∈ even f ↔ sumEven f v := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,j,rfl⟩ := hx
      exact ⟨fun k => (if k=i then 1 else 0) + (if k=j then 1 else 0),
        ⟨1,by simp [sum_add_distrib]⟩,by simp [sum_add_distrib,add_smul,ite_smul]⟩
    | zero => exact ⟨0,by simp,by simp⟩
    | add x y _ _ a b =>
      obtain ⟨u,hu,rfl⟩ := a
      obtain ⟨w,hw,rfl⟩ := b
      exact ⟨u+w,by simpa only [Pi.add_apply,sum_add_distrib] using hu.add hw,
        by simp [add_smul,sum_add_distrib]⟩
    | smul k x _ a =>
      obtain ⟨u,hu,rfl⟩ := a
      exact ⟨k • u,by simpa only [Pi.smul_apply,smul_eq_mul,← mul_sum] using hu.mul_left k,
        by simp [smul_smul,smul_sum]⟩
  rintro ⟨z,⟨k,hk⟩,rfl⟩
  have hd := (even f).sum_mem (t:=univ) (fun i _ =>
    (even f).smul_mem (z i) (ClassicalType.diff_mem f i 0))
  rw [show (∑ i, z i • f i) = (∑ i, z i • (f i - f 0)) + k • (f 0 + f 0) by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hk,add_smul,smul_add]; abel]
  exact (even f).add_mem hd ((even f).smul_mem _ (ClassicalType.sum_mem f 0 0))
end FlatBlocks
end
end PolarHeat
