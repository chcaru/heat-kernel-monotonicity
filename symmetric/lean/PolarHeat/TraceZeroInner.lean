/-
A pair meeting at sixty degrees realizes a scaled Euclidean plane of trace-zero triples, and conversely.
-/
import PolarHeat.TraceZeroLattice

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open ClassicalType
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {r : ℝ} {x y a b c : V}

theorem trace (hx : ‖x‖^2 = 2*r) (hy : ‖y‖^2 = 2*r) (hxy : ⟪x,y⟫ = r) :
    traceForm ![x,y,0] r := by
  intro t ht
  rw [Fin.sum_univ_three] at ht
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    smul_zero,add_zero,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hxy,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hx,hy]
  rw [show t 2 = -(t 0 + t 1) by linarith]
  ring

theorem traceForm.triangular {f : Fin 3 → V} (h : traceForm f r) (hr : 0 < r) :
    Block (Submodule.span ℤ ({f 0 - f 2, f 1 - f 2} : Set V)) := by
  have h₁ (i j : Fin 3) (hi : i ≠ j) : ‖f i - f j‖^2 = 2*r := by
    have ht := h (fun k => (if k=i then 1 else 0) - (if k=j then 1 else 0))
      (by simp [sum_sub_distrib])
    simp only [sub_smul,ite_smul,one_smul,zero_smul,sum_sub_distrib,sum_ite_eq',mem_univ,
      if_true] at ht
    rw [ht]
    have q (k : Fin 3) : (((if k=i then 1 else 0) - (if k=j then 1 else 0)) : ℝ)^2 =
        (if k=i then 1 else 0) + (if k=j then 1 else 0) := by
      by_cases hk : k = i
      · simp [hk,hi]
      by_cases hj : k = j <;> simp [hk,hj,Ne.symm hi]
    simp [q,sum_add_distrib]
    ring
  refine .triangular r _ _ hr (h₁ 0 2 (by decide)) (h₁ 1 2 (by decide)) ?_
  have hu := norm_sub_sq_real (f 0-f 2) (f 1-f 2)
  rw [sub_sub_sub_cancel_right] at hu
  linarith [h₁ 0 1 (by decide),h₁ 0 2 (by decide),h₁ 1 2 (by decide)]
end FlatBlocks
end
end PolarHeat
