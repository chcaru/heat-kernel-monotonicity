/-
The first smooth divided difference of the gradient.
-/
import ClassicalGroups.SymmetricFamily

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


def gap (i j : Fin n) (z : E n) := z.2 i - z.2 j

theorem gap_smooth (i j : Fin n) : ContDiff ℝ ∞ (gap i j) := by unfold gap;fun_prop

theorem gap_unique (hij : i ≠ j) {f g : E n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z : E n, gap i j z ≠ 0 → f z = g z) : f z = g z := by
  by_cases hz : gap i j z = 0
  · have ht : Tendsto (fun x : ℝ => z + x • column i) (𝓝[≠] 0) (𝓝 z) := by
      simpa using (show Continuous (fun x : ℝ => z + x • column i) by fun_prop).continuousWithinAt
        (x := 0) (s := {0}ᶜ) |>.tendsto
    apply tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousAt.tendsto.comp ht) (hg.continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin] with x hx
    apply he
    rw [gap,sub_eq_zero] at hz
    simpa [gap,column,ei,Pi.single_apply,hij.symm,hz] using (show x ≠ 0 from hx)
  exact he z hz

theorem gap_factor (hij : i ≠ j) {f : E n → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ z : E n, z.2 i = z.2 j → f z = 0) (z : E n) :
    gap i j z * quotient (column i) (gap i j) f z = f z := by
  rw [quotient_rule _ _ hf,he (z - _),sub_zero]
  simp [gap,column,ei,hij.symm]

theorem gap_perm (p : Sn n) (i j : Fin n) (z : E n) :
    gap (p i) (p j) (perm p z) = gap i j z := by simp [gap,perm]

theorem perm_cont (p : Sn n) : Continuous (perm p) := by
  exact continuous_fst.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_snd)

namespace Family

variable (F : Family n)

def A (i j : Fin n) := quotient (column i) (gap i j) (F.G i - F.G j)

theorem A_smooth (i j : Fin n) : ContDiff ℝ ∞ (F.A i j) :=
  quotient_smooth _ (gap_smooth i j) ((F.G_smooth i).sub (F.G_smooth j))

theorem A_eq (h : i ≠ j) (z : E n) :
    gap i j z * F.A i j z = F.G i z - F.G j z :=
  gap_factor h ((F.G_smooth i).sub (F.G_smooth j))
    (fun _ he => sub_eq_zero.mpr (F.G_equal he)) z

theorem A_swap (h : i ≠ j) (z : E n) : F.A i j z = F.A j i z := by
  refine gap_unique h (F.A_smooth i j).continuous (F.A_smooth j i).continuous ?_
  intro x hx
  apply mul_left_cancel₀ hx
  rw [F.A_eq h,show gap i j x = -gap j i x by simp [gap],neg_mul,F.A_eq h.symm,neg_sub]

theorem A_perm (h : i ≠ j) (p : Sn n) (z : E n) :
    F.A (p i) (p j) (perm p z) = F.A i j z := by
  refine gap_unique h ((F.A_smooth (p i) (p j)).continuous.comp (perm_cont p))
    (F.A_smooth i j).continuous ?_
  intro x hx
  apply mul_left_cancel₀ hx
  rw [F.A_eq h,Function.comp_apply,← gap_perm p i j x,F.A_eq (p.injective.ne h),F.G_perm,F.G_perm]

theorem A_shift (h : i ≠ j) (z : E n) (r : ℝ) :
    F.A i j (z+r • total n) = F.A i j z := by
  refine gap_unique (z := z) h (f := fun x => F.A i j (x+r • total n))
    ((F.A_smooth i j).continuous.comp (by fun_prop)) (F.A_smooth i j).continuous ?_
  intro x hx
  apply mul_left_cancel₀ hx
  have he : gap i j (x+r • total n) = gap i j x := by simp [gap,total]
  rw [F.A_eq h,← he,F.A_eq h,F.G_shift,F.G_shift]

end Family
end
end HeatKernel.FirstFoot.Branches
