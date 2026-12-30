/-
A regular height vector has strictly positive simple coordinates by the obtuse Gram inequality.
-/
import PolarHeat.BaseConnected

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

abbrev Vertex (R : ι → Factor V) (q : V) := ↥(base R q)
instance vertices : Fintype (Vertex R q) := base_finite.fintype

namespace Frame
variable (f : Frame R q)
include f

theorem coeff {d : Vertex R q → ℝ} (hd : ∑ a, d a • a.val = q) (a : Vertex R q) : 0 < d a := by
  classical
  have h (u : Vertex R q) : 0 < ⟪u.val,∑ b, d b • b.val⟫ := by
    rw [hd]
    exact u.property.1.2
  by_contra! hn
  let A := univ.filter fun u => d u ≤ 0
  let v := ∑ u ∈ A, d u • u.val
  have hv (u : Vertex R q) (hu : u ∈ A) : 0 < ⟪u.val,v⟫ := by
    have he : (∑ b, d b • b.val) = v + ∑ b ∈ univ \ A, d b • b.val :=
      by rw [add_comm]; exact (sum_sdiff (subset_univ A)).symm
    have ht := h u
    rw [he,inner_add_right,inner_sum (univ \ A)] at ht
    have hh : ∑ b ∈ univ \ A, ⟪u.val,d b • b.val⟫ ≤ 0 := by
      apply sum_nonpos
      intro b hb
      have hb' := (Finset.mem_sdiff.mp hb).2
      have e : u ≠ b := fun e => hb' (e ▸ hu)
      rw [real_inner_smul_right]
      apply mul_nonpos_of_nonneg_of_nonpos _ (f.obtuse u.property b.property (e ∘ Subtype.ext))
      exact le_of_not_ge fun hl => hb' (mem_filter.mpr ⟨mem_univ _,hl⟩)
    linarith
  have hk : ⟪v,v⟫ ≤ 0 := by
    conv_lhs => lhs; unfold v
    rw [sum_inner]
    apply sum_nonpos
    intro u hu
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonpos_of_nonneg (mem_filter.mp hu).2 (hv u hu).le
  have hz : v = 0 := inner_self_eq_zero.mp (le_antisymm hk real_inner_self_nonneg)
  simpa [hz] using hv a (mem_filter.mpr ⟨mem_univ _,hn⟩)

theorem coefficients : ∃ d : Vertex R q → ℝ, (∀ a, 0 < d a) ∧ ∑ a, d a • a.val = q := by
  have he : Set.range (fun v : Vertex R q => v.val) = base R q := by ext; simp [Vertex]
  have hm : q ∈ Submodule.span ℝ (Set.range (fun v : Vertex R q => v.val)) := by
    rw [he,f.span]; trivial
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  exact ⟨d,f.coeff hd,hd⟩

end Frame

end
end PolarHeat.Dynkin
