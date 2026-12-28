/-
Uniform bounds on the second and third derivatives in a bounded w interval.
-/
import ClassicalGroups.EdgeTaylor

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
theorem log_jets (W : Domain m T z) (hD : D ∈ Set.Icc (0:ℝ) (1/64)) (k : ℕ) :
    iteratedDeriv k (profileLog m T) D =
      m*(iteratedDeriv k sine D - z/2*iteratedDeriv k (fun x => x^2) D) +
      iteratedDeriv k (adjust z) D + iteratedDeriv k (residue m T z) D := by
  have hs := sine_reg (D := D) (by linarith [small_abs hD])
  have ha := adj_reg W.toScale (small_open hD)
  have hr := res_reg W (small_open hD)
  have hp := shape_reg z (D := D) (by linarith [small_abs hD])
  have hn : AnalyticAt ℝ (fun x => (m:ℝ)*shape z x) D := analyticAt_const.mul hp
  have he : profileLog m T = fun x => ((m:ℝ)*shape z x+adjust z x)+residue m T z x := by
    funext x
    rw [residue]
    ring
  rw [he,iteratedDeriv_fun_add (f := fun x => (m:ℝ)*shape z x+adjust z x) (hn.add ha).contDiffAt hr.contDiffAt,
    iteratedDeriv_fun_add hn.contDiffAt ha.contDiffAt,iteratedDeriv_const_mul _ hp.contDiffAt]
  change _ * iteratedDeriv k (fun x => sine x - z/2*x^2) D + _ + _ = _
  rw [iteratedDeriv_fun_sub hs.contDiffAt (by fun_prop),iteratedDeriv_const_mul _ (by fun_prop)]

theorem adjustment (W : Domain m T z) (hD : D ∈ Set.Icc (0:ℝ) (1/64)) :
    |iteratedDeriv 2 (adjust z) D-amplitude z| ≤ cauchy 3 * D ∧
    |iteratedDeriv 3 (adjust z) D| ≤ cauchy 3 := by
  have h (x : ℝ) (hx : x ∈ Set.Icc 0 D) : |iteratedDeriv 3 (adjust z) x| ≤ cauchy 3 := by
    refine (adj_bound W.toScale (small_abs (Set.Icc_subset_Icc_right hD.2 hx)) 3).trans ?_
    norm_num [cauchy,Nat.factorial]
    linarith [big_pos]
  have hd := control_change hD.1 (fun x hx =>
    step (adj_reg W.toScale (small_open (Set.Icc_subset_Icc_right hD.2 hx))) 2) h
  exact ⟨by rwa [adjust_second] at hd,h D ⟨hD.1,le_rfl⟩⟩

def predicted (m : ℕ) (z : ℝ) := -(m:ℝ)*curvature z + amplitude z

theorem jet_estimates (W : Domain m T z) (hB : 0 < B)
    (hb : ∀ x ∈ Set.Icc (0:ℝ) (1/64), |iteratedDeriv 4 sine x| ≤ B)
    (hD : D ∈ Set.Icc (0:ℝ) (1/64)) :
    |iteratedDeriv 2 (profileLog m T) D-predicted m z| ≤
      m*(B*D^2)+cauchy 3*D+cauchy 2*delta m z ∧
    |iteratedDeriv 3 (profileLog m T) D| ≤ m*(B*D)+2*cauchy 3 := by
  obtain ⟨hs,ht⟩ := sine_estimates hB hb hD
  obtain ⟨ha,hb'⟩ := adjustment W hD
  constructor
  · rw [log_jets W hD,iteratedDeriv_pow]
    have he := unscaled_error W (small_abs hD) 2
    norm_num [Nat.descFactorial,predicted,curvature]
    rw [abs_le] at ht ha he ⊢
    constructor <;> linarith only [mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (α:=ℝ) m),ha.1,ha.2,he.1,he.2]
  rw [log_jets W hD,iteratedDeriv_pow]
  have he := (unscaled_error W (small_abs hD) 3).trans
    (mul_le_of_le_one_right (cauchy_pos _).le W.uniform)
  norm_num [Nat.descFactorial]
  rw [abs_le] at hs hb' he ⊢
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hs.1 (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg (α:=ℝ) m),hb'.1,hb'.2,he.1,he.2]
end
end HeatKernel.FirstFoot.Layer
