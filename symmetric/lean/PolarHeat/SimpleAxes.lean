/-
Equally long simple coroots and their dual weights. The scale r is arbitrary, with coroot lengths squared 2r.
-/
import PolarHeat.CentralTests
import PolarHeat.CubeFrame

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}


def label (r : ℝ) (a : Fin n → V) (x : V) (i : Fin n) :=
  ⟪rescale r (a i),x⟫

structure Frame (r : ℝ) (a w : Fin n → V) : Prop where
  pos : 0 < r
  norm : ∀ i, ‖a i‖^2 = 2*r
  dual : ∀ i j, label r a (w j) i = if i = j then 1 else 0
  span : space a = ⊤

structure Central (r : ℝ) (a : Fin n → V) (L Q : Submodule ℤ V) : Prop where
  sub : Q ≤ L
  axis : ∀ i,a i ∈ Q
  integer : ∀ z ∈ L, ∀ i, ∃ b : ℤ, label r a z i = b

namespace Frame
variable (h : Frame r a w)
include h

lemma value (x : V) (i) : ⟪a i,x⟫ = r * label r a x i := by
  rw [label,rescale,real_inner_smul_left,mul_inv_cancel_left₀ h.pos.ne']

lemma pair (i j) : ⟪a i,w j⟫ = if i=j then r else 0 := by
  rw [h.value,h.dual]
  split <;> simp

lemma vanish (he : ∀ i,label r a x i = 0) : x = 0 := by
  have ha (y) (hy : y ∈ space a) : ⟪y,x⟫ = 0 := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      rw [h.value,he,mul_zero]
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left,hu,hv,zero_add]
    | smul c v _ hv => rw [real_inner_smul_left,hv,mul_zero]
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (ha x (by rw [h.span];trivial))

lemma ext (he : ∀ i,label r a x i = label r a y i) : x = y :=
  sub_eq_zero.mp (h.vanish fun i => (inner_sub_right ..).trans (sub_eq_zero.mpr (he i)))

lemma expand (x : V) : x = ∑ i,label r a x i • w i := by
  apply h.ext
  intro j
  have he (i) : ⟪rescale r (a j),w i⟫ = if j=i then 1 else 0 := h.dual j i
  simp [label,inner_sum,real_inner_smul_right,he]

lemma weight_sum (i) : ⟪a i,∑ j,w j⟫ = r := by simp [inner_sum,h.pair]

lemma compare (hp : ∀ i j, 0 ≤ ⟪w i,w j⟫)
    (hd : ∀ i,0 ≤ label r a z i) (hi : label r a z i = 1) : ‖w i‖^2 ≤ ‖z‖^2 := by
  have he (j) : ⟪w j,z⟫ = ∑ k, label r a z k * ⟪w j,w k⟫ := by
    conv_lhs => rhs;rw [h.expand z]
    rw [inner_sum]
    simp only [real_inner_smul_right]
  have hv (j) : 0 ≤ ⟪w j,z⟫ := (he j).symm ▸ sum_nonneg fun k _ => mul_nonneg (hd k) (hp j k)
  have hh : ‖w i‖^2 ≤ ⟪w i,z⟫ := by
    rw [he,← real_inner_self_eq_norm_sq]
    simpa only [hi,one_mul] using single_le_sum (f := fun k => label r a z k * ⟪w i,w k⟫)
      (fun k _ => mul_nonneg (hd k) (hp i k)) (mem_univ i)
  refine hh.trans ?_
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [h.expand z]
  rw [sum_inner]
  simp only [real_inner_smul_left]
  simpa only [hi,one_mul] using single_le_sum (f := fun j => label r a z j * ⟪w j,z⟫)
    (fun j _ => mul_nonneg (hd j) (hv j)) (mem_univ i)

end Frame
end
end PolarHeat.Exceptional
