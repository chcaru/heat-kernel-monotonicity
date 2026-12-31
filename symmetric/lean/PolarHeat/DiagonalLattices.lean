/-
Two rank-two period lattices in their rotated square bases.
-/
import PolarHeat.EighthTurn

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open ClassicalType
variable {a : Fin 2 → V}

theorem two_cubes (a : Fin 2 → V) :
    even a = cube (diagonal a) ∧ half a = cube (halfDiagonal a) := by
  rw [ClassicalType.even_two,half_two]
  constructor
  · rw [diagonal,← neg_sub (a 0) (a 1),neg_axis]
  · have he : halfDiagonal a =
        ![(1/2:ℝ) • a 0 + (1/2:ℝ) • a 1,-((1/2:ℝ) • a 0 - (1/2:ℝ) • a 1)] := by
      funext i
      fin_cases i <;> simp [halfDiagonal,diagonal,smul_add,smul_sub,neg_sub]
    rw [he,neg_axis]

theorem two_charts (h : Chart r a) :
    Chart (2*r) (diagonal a) ∧ Chart (r/2) (halfDiagonal a) := by
  have he := h.hf.ortho 0 1 (by decide)
  have hu : ‖a 0+a 1‖^2 = 2*r := by rw [norm_add_sq_real,h.size,h.size,he];ring
  have hv : ‖a 1-a 0‖^2 = 2*r := by
    rw [norm_sub_sq_real,h.size,h.size,real_inner_comm,he];ring
  have ho : ⟪a 0+a 1,a 1-a 0⟫ = 0 := by
    rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_comm (a 0) (a 1),he,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h.size,h.size]
    ring
  have hr := h.positive
  have hd : space (diagonal a) = ⊤ := by
    let S := space (diagonal a)
    have hp : a 0+a 1 ∈ S := space_mem (diagonal a) 0
    have hm : a 1-a 0 ∈ S := space_mem (diagonal a) 1
    apply top_unique
    rw [← h.spans]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · convert! S.smul_mem (1/2:ℝ) (S.sub_mem hp hm) using 1
      change a 0 = _;module
    convert! S.smul_mem (1/2:ℝ) (S.add_mem hp hm) using 1
    change a 1 = _;module
  have hh : halfDiagonal a = ![(1/2:ℝ) • diagonal a 0,(1/2:ℝ) • diagonal a 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hh]
  refine ⟨⟨square_two (by positivity) hu hv ho,hd⟩,?_,?_⟩
  · change Square ![(1/2:ℝ) • (a 0+a 1),(1/2:ℝ) • (a 1-a 0)] _
    apply square_two (by positivity)
    · rw [norm_smul,mul_pow,hu,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)];ring
    · rw [norm_smul,mul_pow,hv,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)];ring
    rw [real_inner_smul_left,real_inner_smul_right,ho,mul_zero,mul_zero]
  exact scale_pair hd
end
end PolarHeat.Enlarged
