/-
Strict comparison presentations for both B₂ and C₂ and for BC₂.
-/
import PolarHeat.RankTwoGrid

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


variable {a : Fin 2 → V}

lemma span_pair (h : space a = ⊤) : space ![a 0,a 1] = ⊤ := by
  have he : ![a 0,a 1] = a := by funext i;fin_cases i <;> rfl
  rwa [he]

lemma scale_pair (h : space a = ⊤) :
    space ![(1/2:ℝ) • a 0,(1/2:ℝ) • a 1] = ⊤ := by
  let W := space ![(1/2:ℝ) • a 0,(1/2:ℝ) • a 1]
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have he : (1/2:ℝ) • a i ∈ W := by
    fin_cases i
    · exact space_mem _ 0
    exact space_mem _ 1
  convert! W.smul_mem (2:ℝ) he using 1
  module

lemma Data.small_rows (d : Data r s l m a R L) (g : V → ℝ) (hg : Function.Even g) :
    mass R g = s * (g (rescale r (a 0)) + g (rescale r (a 1))) +
      l * (g ((2:ℝ) • rescale r (a 0)) + g ((2:ℝ) • rescale r (a 1))) +
      m * pair g (rescale r (a 0)) (rescale r (a 1)) := by
  rw [d.rows g hg]
  simp (config := {decide := true}) [Fin.sum_univ_two,pair_swap hg (rescale r (a 0)) (rescale r (a 1))]
  ring

lemma Data.even_B2 (h : Data r s 0 m a R L) : PositiveForm R (even a) := by
  rw [even_two]
  refine positive_diagonal h.short h.middle.le h.positive (h.size _) (h.size _)
    (h.hf.ortho _ _ (by decide)) (span_pair h.spans) ?_
  intro g hg
  rw [h.small_rows g hg,zero_mul,add_zero]

lemma Data.half_C2 (h : Data r 0 l m a R L) : PositiveForm R (half a) := by
  rw [half_two]
  have hr := h.positive
  have hh (i) : ‖(1/2:ℝ) • a i‖ ^ 2 = r/4 := by
    rw [norm_smul,mul_pow,h.size,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  let u := (1/2:ℝ) • a 0
  let v := (1/2:ℝ) • a 1
  have ho : ⟪u,v⟫ = 0 := by
    simp [u,v,real_inner_smul_left,real_inner_smul_right,h.hf.ortho 0 1 (by decide)]
  rw [← cube_two]
  refine PositiveForm.box _ (r/2) (square_two (by positivity) ?_ ?_ ?_)
    (span_turn (scale_pair h.spans)) ?_
  · rw [norm_add_sq_real,hh,hh,ho];ring
  · rw [norm_sub_sq_real,hh,hh,ho];ring
  · change ⟪u+v,u-v⟫ = 0
    rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_comm u v,ho,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr (by rw [zero_add,add_zero]; exact (hh _).trans (hh _).symm)
  let A := rescale r (a 0)
  let B := rescale r (a 1)
  have he : rescale (r/2) ∘ ![u+v,u-v] = ![A+B,A-B] := by
    funext i
    fin_cases i <;> simp [u,v,A,B,rescale] <;> module
  rw [he]
  refine list_two h.middle.le le_rfl h.long ?_
  intro g hg
  rw [h.small_rows g hg,zero_mul,zero_add,zero_mul,add_zero,pair,pair,
    show A+B-(A-B) = (2:ℝ) • B by module,show A+B+(A-B) = (2:ℝ) • A by module]
  unfold A B
  ring


theorem Data.rank_two (h : Data r s l m a R L) (hr : 0 < s ∨ 0 < l) :
    PositiveForm R L := by
  by_cases he : L ≤ cube a
  · rcases integral_options h.lo he with hx|hx
    · by_cases hl : 0 < l
      · exact h.box (le_antisymm he (h.doubled hl))
      obtain rfl := h.long.antisymm (le_of_not_gt hl)
      rw [hx]
      exact h.even_B2
    exact h.box hx
  have hs : ¬0 < s := fun e => he (h.single e)
  have hl := h.doubled (hr.resolve_left hs)
  obtain rfl := h.short.antisymm (le_of_not_gt hs)
  rw [half_eq hl h.hi he]
  exact h.half_C2
end
end PolarHeat.ClassicalType
