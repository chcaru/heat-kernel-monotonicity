/-
Exact factorization and behavior of a critical contact under
a splitting. The subgroup factors may have less than full rank.
-/
import PolarHeat.Theta
import PolarHeat.Contact
import PolarHeat.OrthogonalSplit

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {L S T : Submodule ℤ V} {q : V}

def Orth (q : V) (T : Submodule ℤ V) : Prop := ∀ z ∈ T, ⟪q, z⟫ = 0

omit [FiniteDimensional ℝ V] in
lemma Split.contacts_iff (h : Split L S T) (e : Orth q T) (z : V) :
    Nearest L q z ↔ Nearest S q z := by
  have eq (x) (hx : x ∈ S) (y) (hy : y ∈ T) :
      ‖q - (x + y)‖ ^ 2 = ‖q - x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [← sub_sub, norm_sub_sq_real, inner_sub_left, e y hy, h.ortho x hx y hy]
    ring
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := h.decompose hz.1
    have hl := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hz.2 _ (h.le hx))
    rw [eq x hx y hy] at hl
    have he : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg y])
    subst y
    simp only [add_zero] at hz ⊢
    exact ⟨hx, fun _ hw => hz.2 _ (h.le hw)⟩
  · intro hz
    refine ⟨h.le hz.1, fun w hw => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := h.decompose hw
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), eq x hx y hy]
    exact le_add_of_le_of_nonneg ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hz.2 x hx))
      (sq_nonneg _)

omit [FiniteDimensional ℝ V] in
lemma Split.contact (h : Split L S T) (c : Contact S q) : Contact L q ∧ Orth q T := by
  obtain ⟨s, hs, a, hp, ha, he⟩ := c
  have ho : Orth q T := by
    intro z hz
    have e := congrArg (fun x => ⟪x, z⟫) he
    simp only [sum_inner, real_inner_smul_left, inner_sub_left, inner_zero_left] at e
    have hl (i) (hi : i ∈ s) : a i * (⟪q, z⟫ - ⟪i, z⟫) = a i * ⟪q, z⟫ := by
      rw [h.ortho i ((hs i).mp hi).1 z hz, sub_zero]
    rw [sum_congr rfl hl, ← sum_mul, ha, one_mul] at e
    exact e
  exact ⟨⟨s, fun z => (hs z).trans (h.contacts_iff ho z).symm, a, hp, ha, he⟩, ho⟩

def Split.combine (h : Split L S T) (z : S × T) : L :=
  ⟨(z.1 : V) + z.2, L.add_mem (h.le z.1.2) (h.symm.le z.2.2)⟩

omit [FiniteDimensional ℝ V] in
lemma Split.bijective (h : Split L S T) : Function.Bijective h.combine := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    have eq : (a : V) + b = (c : V) + d := congrArg Subtype.val e
    have es : (a : V) - c = (d : V) - b := sub_eq_sub_iff_add_eq_add.mpr
      (by rw [eq, add_comm (c : V)])
    have he := h.inter_eq (S.sub_mem a.2 c.2) (es.symm ▸ T.sub_mem d.2 b.2)
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp he))
      (Subtype.ext (sub_eq_zero.mp (es.symm.trans he)).symm)
  · intro x
    obtain ⟨a, ha, b, hb, e⟩ := h.decompose x.2
    exact ⟨(⟨a,ha⟩, ⟨b,hb⟩), Subtype.ext e⟩

lemma Split.factor (h : Split L S T) [DiscreteTopology L]
    {s : ℝ} (hs : 0 < s) {x y : V} (hx : Orth x T) (hy : Orth y S) (hxy : ⟪x, y⟫ = 0) :
    theta L s (x + y) = theta S s x * theta T s y := by
  haveI : DiscreteTopology S := discrete_subperiod h.le
  haveI : DiscreteTopology T := discrete_subperiod h.symm.le
  have ha := gaussian_sum S x hs
  have hb := gaussian_sum T y hs
  unfold theta bell
  rw [← (Equiv.ofBijective h.combine h.bijective).tsum_eq,
    ha.tsum_mul_tsum hb (ha.mul_of_nonneg hb (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le))]
  apply tsum_congr
  rintro ⟨a,b⟩
  have he : ⟪x - (a : V), y - (b : V)⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hx b b.2,
        h.ortho _ a.2 _ b.2, real_inner_comm y (a : V), hy a a.2, hxy]
    simp
  change exp (-s * ‖x + y - ((a : V) + b)‖ ^ 2) = _
  rw [add_sub_add_comm, norm_add_sq_real, he, ← exp_add]
  congr 1
  ring
end
end PolarHeat
