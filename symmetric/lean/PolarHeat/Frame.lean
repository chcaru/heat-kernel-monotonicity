/-
Orthogonal coordinates of arbitrary nonzero lengths on the
supporting subspace. No choice of a square root of the scale is needed.
-/
import PolarHeat.Order

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} [Fintype ι] {f : ι → V} {x y : V}

def space (f : ι → V) := Submodule.span ℝ (Set.range f)
def orthant (f : ι → V) : Set V := {x | x ∈ space f ∧ ∀ i, 0 ≤ ⟪f i,x⟫}

structure Frame (f : ι → V) : Prop where
  pos : ∀ i, 0 < ‖f i‖ ^ 2
  ortho : ∀ i j, i ≠ j → ⟪f i,f j⟫ = 0

omit [Fintype ι] in
lemma space_mem (f : ι → V) (i : ι) : f i ∈ space f := Submodule.subset_span ⟨i,rfl⟩

lemma Frame.coordinates (h : Frame f) (t : ι → ℝ) :
    ∃ c, ∀ i, ⟪f i,c⟫ = t i := by
  classical
  refine ⟨∑ i, (t i / ‖f i‖ ^ 2) • f i, fun i => ?_⟩
  rw [inner_sum, sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (h.pos i).ne']
  · exact fun j _ e => by rw [real_inner_smul_right, h.ortho i j e.symm, mul_zero]
  · simp

lemma Frame.form (h : Frame f) (hx : x ∈ space f) (y : V) :
    ⟪x,y⟫ = ∑ i, ⟪f i,x⟫ / ‖f i‖ ^ 2 * ⟪f i,y⟫ := by
  classical
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    rw [sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, div_self (h.pos i).ne', one_mul]
    · exact fun j _ e => by rw [h.ortho j i e, zero_div, zero_mul]
    · simp
  | zero => simp
  | add x z _ _ hx hz =>
    simp only [inner_add_left, inner_add_right, add_div, add_mul, sum_add_distrib, hx, hz]
  | smul k x _ hx =>
    rw [real_inner_smul_left, hx, mul_sum]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_right]; ring

lemma Frame.acute (h : Frame f) (hx : x ∈ orthant f) (hy : y ∈ orthant f) :
    0 ≤ ⟪x,y⟫ := by
  rw [h.form hx.1]
  exact sum_nonneg fun i _ => mul_nonneg (div_nonneg (hx.2 i) (h.pos i).le) (hy.2 i)

lemma Frame.size (h : Frame f) {r : ℝ} (hr : 0 < r) (hk : ∑ i, r / ‖f i‖ ^ 2 ≤ 1)
    (hx : x ∈ space f) (hc : ∀ i, ⟪f i,x⟫ ∈ Set.Icc (0 : ℝ) r) : ‖x‖ ^ 2 ≤ r := by
  rw [← real_inner_self_eq_norm_sq, h.form hx]
  refine le_trans ?_ (mul_le_of_le_one_left hr.le hk)
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul (div_le_div_of_nonneg_right (hc i).2 (h.pos i).le)
    (hc i).2 (hc i).1 (div_nonneg hr.le (h.pos i).le)

omit [Fintype ι] in
lemma orthant_scale (hx : x ∈ orthant f) (a : ℝ) (ha : 0 ≤ a) : a • x ∈ orthant f :=
  ⟨(space f).smul_mem _ hx.1, fun i => by
    rw [real_inner_smul_right]
    exact mul_nonneg ha (hx.2 i)⟩


omit [Fintype ι] in
lemma orthant_closed [FiniteDimensional ℝ V] (f : ι → V) : IsClosed (orthant f) := by
  change IsClosed ((space f : Set V) ∩ {x | ∀ i, 0 ≤ ⟪f i,x⟫})
  refine (space f).closed_of_finiteDimensional.inter ?_
  rw [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_const.inner continuous_id)

omit [Fintype ι] in
lemma space_support {A : Set V} (h : ∀ a ∈ A, a ∈ space f) :
    ∀ z ∈ Submodule.span ℤ A, z ∈ space f :=
  fun _ hz => (Submodule.span_le.mpr (show A ⊆ ((space f).restrictScalars ℤ : Set V) from
    fun _ ha => h _ ha)) hz
end
end PolarHeat
