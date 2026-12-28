/-
Strict increase in time at a nonidentity global minimum, from strict positivity and convolution.
-/
import ClassicalGroups.ProjectivePlane
import ClassicalGroups.Peak
import SmallRanks.NoPlateaus
import SmallRanks.Detector

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

open MeasureTheory SmallRanks MatrixHeat

theorem growing_minimum (hn : 0 < n) (P : SU n) (hp : P ≠ 1)
    (h : ∀ t, 0 < t → ∀ Q : SU n, density t P ≤ density t Q) :
    StrictMonoOn (fun t => density t P) (Set.Ioi 0) := by
  intro t ht s _ hs
  obtain ⟨r,hr,rfl⟩ : ∃ r, 0 < r ∧ s=t+r := ⟨s-t,sub_pos.mpr hs,by ring⟩
  change 0 < t at ht
  have hc : Continuous (heat t (1 : SU n)) :=
    (density_cont hn ht).comp (continuous_const.mul continuous_id)
  have hd : Continuous (fun Q => heat r Q P) :=
    (density_cont hn hr).comp (continuous_inv.mul continuous_const)
  let g := fun Q => (heat t 1 Q - density t P)*heat r Q P
  have hg : Continuous g := (hc.sub continuous_const).mul hd
  have h0 : ∀ x, 0 ≤ g x := by
    intro Q
    apply mul_nonneg _ (heat_pos hn hr _ _).le
    simpa [heat] using sub_nonneg.mpr (h t ht Q)
  have h1 : 0 < g 1 := by
    apply mul_pos _ (heat_pos hn hr _ _)
    simpa [heat] using sub_pos.mpr (peak_strict hn ht hp)
  have hl := positive_integral hn hg h0 h1
  have hm : (∫ Q, heat r Q P ∂haar hn) = 1 := by
    simpa only [heat_symm hn hr P] using heat_mass hn hr P
  unfold g at hl
  simp only [sub_mul] at hl
  rw [integral_sub (haar_integrable hn (hc.fun_mul hd)) (haar_integrable hn
    ((continuous_const (y := density t P)).fun_mul hd)),heat_convolution hn ht hr,integral_const_mul,hm,mul_one,
    heat,inv_one,one_mul] at hl
  exact sub_pos.mp hl

theorem three_minimum (t : ℝ) (ht : 0 < t) (P : SU 3) :
    density t (scalar (0:Fin 3) 1) ≤ density t P :=
  (Triangle.minima ht _).mpr (.inl rfl) P

theorem three_growing : StrictMonoOn (fun t => density t (scalar (0:Fin 3) 1)) (Set.Ioi 0) :=
  growing_minimum (by decide) _ (nonidentity (by decide) _).symm three_minimum
end
end HeatKernel.FirstFoot.Transitions
