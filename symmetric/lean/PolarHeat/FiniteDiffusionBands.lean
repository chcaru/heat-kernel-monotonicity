/-
A compact image contains only finitely many separated eigenvectors above any positive threshold.
-/
import PolarHeat.DiffusionExpansion

open Filter Module Real
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Diffusion
variable {T : ℝ → H →L[ℝ] H} (d : Diffusion T) {s t a b : ℝ} {x y : H}
include d

def bands (T : ℝ → H →L[ℝ] H) : Set ℝ :=
  {a | 0 < a ∧ ∃ x : H, x ≠ 0 ∧ T 1 x = a • x}

omit [CompleteSpace H] d in
theorem unit (i : bands T) : ∃ x : H, ‖x‖ = 1 ∧ T 1 x = i.val • x := by
  obtain ⟨x,hx,he⟩ := i.property.2
  exact ⟨‖x‖⁻¹ • x,norm_smul_inv_norm (𝕜 := ℝ) hx,
    by rw [map_smul,he,smul_comm]⟩

omit [CompleteSpace H] in
theorem apart {i j : bands T} (h : i ≠ j) (hx : ‖x‖ = 1)
    (hi : T 1 x = i.val • x) (hj : T 1 y = j.val • y) :
    i.val ≤ dist (T 1 x) (T 1 y) := by
  have ho : ⟪x,y⟫ = 0 := by
    have he := d.symm 1 one_pos x y
    rw [hi,hj,real_inner_smul_left,real_inner_smul_right] at he
    exact (mul_eq_zero.mp (show (i.val-j.val)*⟪x,y⟫ = 0 by rw [sub_mul,he,sub_self])).resolve_left
      (sub_ne_zero.mpr (fun e => h (Subtype.ext e)))
  have hz : i.val^2 ≤ dist (T 1 x) (T 1 y)^2 := by
    rw [dist_eq_norm,norm_sub_sq_real,hi,hj,real_inner_smul_left,real_inner_smul_right,ho,
      norm_smul,Real.norm_eq_abs,abs_of_pos i.property.1,hx,mul_one]
    linarith [sq_nonneg ‖j.val • y‖]
  exact le_of_sq_le_sq hz dist_nonneg

omit [CompleteSpace H] in
theorem finite (r : ℝ) : {i : bands T | -log i.val ≤ r}.Finite := by
  choose v hv he using unit (T := T)
  obtain ⟨K,hK,hi⟩ := d.compact.image_closedBall_subset_compact 1
  obtain ⟨F,_,hf,hc⟩ := hK.finite_cover_balls (half_pos (exp_pos (-r)))
  have hp (i : bands T) : ∃ z ∈ F, dist (T 1 (v i)) z < exp (-r)/2 := by
    obtain ⟨z,hz,hd⟩ := Set.mem_iUnion₂.mp (hc (hi ⟨v i,by simp [Metric.mem_closedBall,hv],rfl⟩))
    exact ⟨z,hz,Metric.mem_ball.mp hd⟩
  choose f hF h using hp
  refine Set.Finite.of_injOn (f := f) (fun i _ => hF i) ?_ hf
  intro i hri j _ eq
  by_contra hn
  have hl : exp (-r) ≤ i.val := by
    rw [← Real.le_log_iff_exp_le i.property.1]
    exact neg_le.mp hri
  have ht := (hl.trans (d.apart hn (hv i) (he i) (he j))).trans
    (dist_triangle_right _ _ (f i))
  rw [eq] at ht
  have hd := h i
  rw [eq] at hd
  linarith [h j]
end Diffusion
end
end PolarHeat
