/-
Unnormalized axes, their duals, and the nearest-point chamber of a scaled cubic lattice.
-/
import PolarHeat.RadialModel
import PolarHeat.IntegralSpan

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {n : ℕ} {f : Fin (n+1) → V} {x : V} {r : ℝ} {w : Mirror V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


def rescale (r : ℝ) (a : V) := r⁻¹ • a

def cube (f : Fin (n+1) → V) := Submodule.span ℤ (Set.range f)

structure Square (f : Fin (n+1) → V) (r : ℝ) : Prop where
  hf : Frame f
  size : ∀ i, ‖f i‖ ^ 2 = r

namespace Square

variable (h : Square f r)
include h

lemma positive : 0 < r := (h.size 0) ▸ h.hf.pos 0

lemma dual (i j) : ⟪rescale r (f i),f j⟫ = if i = j then 1 else 0 := by
  rw [rescale,real_inner_smul_left]
  split
  next e => rw [e,real_inner_self_eq_norm_sq,h.size,inv_mul_cancel₀ h.positive.ne']
  next ne => rw [h.hf.ortho i j ne,mul_zero]

omit h in
lemma coord (x : V) (i) : ⟪rescale r (f i),x⟫ = ⟪f i,x⟫ / r := by
  rw [rescale,real_inner_smul_left,inv_mul_eq_div]

lemma interior (hx : InteriorPoint (panels f) x) :
    StrictAnti (fun i => ⟪rescale r (f i),x⟫) ∧ ∀ i, ⟪rescale r (f i),x⟫ ∈ Set.Ioo (0:ℝ) (1/2) := by
  have hx' : InteriorPoint (panels f) x := hx
  simp [InteriorPoint,panels,Mirror.cut,inner_sub_left,h.size] at hx'
  have ha : StrictAnti (fun i => ⟪f i,x⟫) :=
    Fin.strictAnti_iff_succ_lt.mpr fun i => by linarith [hx'.2.2 i]
  simp_rw [coord]
  have hr := h.positive
  refine ⟨fun i j hij => div_lt_div_of_pos_right (ha hij) hr,fun i => ⟨?_,?_⟩⟩
  · exact div_pos (hx'.2.1.trans_le (ha.antitone (Fin.le_last i))) hr
  have h0 : ⟪f i,x⟫ ≤ ⟪f 0,x⟫ := ha.antitone (Fin.zero_le i)
  rw [div_lt_iff₀ hr]
  linarith [hx'.1]

lemma alone (hx : x ∈ region (panels f)) (hl : x ∈ cube f) : x = 0 := by
  have hi : ∀ u ∈ Set.range f, ∀ v ∈ Set.range f, Multiple r ⟪u,v⟫ := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    by_cases e : i = j
    · exact ⟨1,by simp [e,h.size]⟩
    exact ⟨0,by simp [h.hf.ortho i j e]⟩
  have he (i) : ⟪f i,x⟫ = 0 := by
    obtain ⟨k,hk⟩ := integral_pair hi
      (Submodule.subset_span (Set.mem_range_self i)) hl
    have hb := panels_bounds (show ‖f 0‖ ^ 2 = 2 * (r/2) by rw [h.size];ring) x hx i
    have hr := h.positive
    have hk0 : (k:ℝ) ≤ 0 := by
      by_contra! e
      have e' : (1:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt (show (0:ℤ)<k by exact_mod_cast e)
      nlinarith [hb.2]
    exact le_antisymm (hk.trans_le (mul_nonpos_of_nonpos_of_nonneg hk0 hr.le)) hb.1
  have hs : x ∈ space f := space_support (f := f) (A := Set.range f)
    (by rintro _ ⟨i,rfl⟩; exact space_mem _ _) _ hl
  simpa [he] using h.hf.form hs x

end Square
end
end PolarHeat.PDE
