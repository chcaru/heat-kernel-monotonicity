/-
Every function in the tensor span has a finite exact expansion in its dual coordinates.
-/
import PolarHeat.ZonalCoefficient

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

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable {B : Fin (n+1) → ℕ} {T : (V → ℝ) →ₗ[ℝ] ℝ}

variable {τ : Type} {D : Spectrum V τ} {F G : V → ℝ}

theorem Pole.reconstruct (p : Pole r s f D T) (hs : 0 < s) (h : F ∈ span r s f) :
    ∀ᶠ S : Finset (Fin (n+1) → ℕ) in atTop,
      ∑ J ∈ S, dual r s f T J F • tensor r s f J = F := by
  induction h using Submodule.span_induction with
  | zero => simp
  | mem F hF =>
    obtain ⟨B,hB,rfl⟩ := hF
    filter_upwards [eventually_ge_atTop {B}] with S hS
    rw [sum_eq_single_of_mem B (singleton_subset_iff.mp hS)]
    · rw [p.pairing hs _ hB,if_pos rfl,one_smul]
    intro J _ hj
    rw [p.pairing hs _ hB,if_neg hj,zero_smul]
  | add F G _ _ hF hG =>
    filter_upwards [hF,hG] with S a b
    simp_rw [map_add,add_smul,sum_add_distrib,a,b]
  | smul c F _ hF =>
    filter_upwards [hF] with S a
    simp_rw [map_smul,smul_assoc,← smul_sum,a]

theorem Pole.coeff_layer (p : Pole r s f D T) (J : Fin (n+1) → ℕ) (e : ℝ) :
    dual r s f T J (D.layer (rate e)) =
      (Set.indicator {B : Fin (n+1) → ℕ | Aligned B ∧ level r s B = rate e}
        (fun B => (sizeSq s B)⁻¹)) J := by
  classical
  simp only [dual,LinearMap.coe_mk,AddHom.coe_mk,Set.indicator,Set.mem_setOf_eq]
  by_cases h : Aligned J
  · rw [if_pos h,p.coefficient _ h]
    simp only [and_iff_right h]
    split
    · rw [mul_comm,div_mul_eq_div_div,div_self p.pos.ne',one_div]
    exact zero_div _
  simp [h]

end Spheres
end
end PolarHeat.ClassicalType
