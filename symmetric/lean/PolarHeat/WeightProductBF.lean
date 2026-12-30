/-
The explicit product B(x)F(x) in the normal coordinates at the contracted point.
-/
import PolarHeat.ContractedWeight
import PolarHeat.LogProductIdentity

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

open MeasureTheory
variable [FiniteDimensional ℝ V] {ε : ℝ}

def faceB (R : ι → Factor V) (q z : V) :=
  ∏ i ∈ walls R q, |⟪(R i).a,z-q⟫| ^ ((R i).m/2)

def BF (R : ι → Factor V) (q z : V) := faceB R q z * faceF R q z

omit [FiniteDimensional ℝ V] in
lemma BF_near (R : ι → Factor V) (q : V) (he : 0 < ε) (hl : ε < 1) :
    ∀ᶠ z in 𝓝 ((1-ε) • q), BF R q z =
      exp (wallLog R q (z-q)) * exp (logProduct R q z) := by
  have hw : ∀ᶠ z in 𝓝 ((1-ε) • q), ∀ i ∈ walls R q, ⟪(R i).a,z-q⟫ ≠ 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ walls R q
    · have hw := mem_walls.mp hi
      have hn : ⟪(R i).a,q⟫ ≠ 0 := abs_pos.mp (hw.symm ▸ one_pos)
      have hc : Continuous (fun z => ⟪(R i).a,z-q⟫) := by fun_prop
      refine (hc.continuousAt.eventually_ne ?_).mono fun _ hz _ => hz
      rw [show (1-ε) • q - q = (-ε) • q by module,real_inner_smul_right]
      exact mul_ne_zero (neg_ne_zero.mpr he.ne') hn
    simp [hi]
  have hf : ∀ᶠ z in 𝓝 ((1-ε) • q), ∀ i, ⟪(R i).a,q⟫ ≠ 0 → ⟪(R i).a,z⟫ ≠ 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : ⟪(R i).a,q⟫ = 0
    · simp [hi]
    have hc : Continuous (fun z => ⟪(R i).a,z⟫) := by fun_prop
    refine (hc.continuousAt.eventually_ne ?_).mono fun _ hz _ => hz
    rw [real_inner_smul_right]
    exact mul_ne_zero (sub_pos.mpr hl).ne' hi
  filter_upwards [hw,hf] with z hz ha
  rw [BF,faceB,faceF,wallLog,logProduct,exp_sum,exp_sum]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [rpow_def_of_pos (abs_pos.mpr (hz i hi)),log_abs,mul_comm]
  refine prod_congr rfl fun i hi => ?_
  rw [rpow_def_of_pos (abs_pos.mpr (ha i (mem_filter.mp hi).2)),mul_comm]

end
end PolarHeat.Stratum
