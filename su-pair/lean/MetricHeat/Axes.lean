/-
Choose orthonormal tangent coordinates for the real trace metric. The
ambient operator norm is used for calculus only. We choose the orthonormal
basis in a separate real vector space, with no competing norms.
-/
import FirstFoot.GeometricIntrinsic
import FirstFoot.GeometricSpeed
import FirstFoot.GeometricCanonical

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

def directions (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := {X | Tangent X}
  zero_mem' := ⟨by simp,by simp⟩
  add_mem' := by
    intro X Y h k
    exact ⟨by rw [star_add,h.1,k.1,neg_add],by rw [trace_add,h.2,k.2,zero_add]⟩
  smul_mem' := by
    intro c X h
    exact ⟨by rw [star_smul,star_trivial,h.1,smul_neg],by rw [trace_smul,h.2,smul_zero]⟩

theorem speed_zero {X : Mat n} (hz : speedSq X = 0) : X = 0 := by
  ext i j
  have hj := (sum_eq_zero_iff_of_nonneg (fun k _ => energy_nonneg (colVec X k))).mp hz j
    (mem_univ _)
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (X k j))).mp hj i (mem_univ _))

theorem pairing_self {X : Mat n} (h : Tangent X) : pairing X X = speedSq X := by
  rw [speed_trace,h.1,neg_mul,trace_neg]
  rfl

@[implicit_reducible]
def realCore (n : ℕ) : InnerProductSpace.Core ℝ (directions n) where
  inner x y := pairing x.val y.val
  conj_inner_symm x y := pairing_symm _ _
  re_inner_nonneg x := (pairing_self x.property).symm ▸ speedSq_nonneg x.val
  add_left x y z := by
    change pairing (x.val+y.val) z.val = _
    simp only [pairing,add_mul,trace_add,neg_add,Complex.add_re]
  smul_left x y c := by
    change pairing (c • x.val) y.val = c * pairing x.val y.val
    rw [pairing_symm,pairing_smul]
  definite x h := Subtype.ext (speed_zero ((pairing_self x.property).symm.trans h))

theorem real_basis {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (C : InnerProductSpace.Core ℝ E) :
    ∃ B : Fin (Module.finrank ℝ E) → E,
      (∀ i j, C.inner (B i) (B j) = if i = j then 1 else 0) ∧
      ∀ X, (∑ i, C.inner X (B i) • B i) = X := by
  letI : InnerProductSpace.Core ℝ E := C
  letI : NormedAddCommGroup E := C.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore C.toCore
  let b := stdOrthonormalBasis ℝ E
  refine ⟨b,b.inner_eq_ite,fun X => ?_⟩
  convert b.sum_repr' X using 1
  exact sum_congr rfl fun i _ => congrArg (· • b i) (real_inner_comm _ _)

variable {d : ℕ}

/-- A real orthonormal basis, with reconstruction stated in matrix coordinates. -/
structure Axes (B : Fin d → Mat n) : Prop extends Frame B where
  gram : ∀ i j, pairing (B i) (B j) = if i = j then 1 else 0

theorem axes_exist (n : ℕ) : ∃ d, ∃ B : Fin d → Mat n, Axes B := by
  obtain ⟨b,hb,hs⟩ := real_basis (realCore n)
  refine ⟨_,fun i => (b i).val,⟨⟨fun i => (b i).property,?_⟩,hb⟩⟩
  intro X hX
  let x : directions n := ⟨X,hX⟩
  have h := congrArg (directions n).subtype (hs x)
  simp only [map_sum,map_smul] at h
  exact h

end
end HeatKernel.FirstFoot.MetricHeat
