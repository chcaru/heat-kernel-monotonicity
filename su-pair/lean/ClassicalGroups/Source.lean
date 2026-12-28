/-
Point source for arbitrary continuous tests. Decay of the expected
trace deficit controls escape from every neighborhood of the pole.
-/
import ClassicalGroups.Expectation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

open MeasureTheory

variable {r : ℕ} {t : ℝ} {f g : Coord r → ℝ}

theorem law_integrable (ht : 0 < t) (hf : Continuous f) :
    Integrable (fun u => G.law t u * f (folded u)) (cubeMeasure r) :=
  integrable_cube ((G.law_cont r ht).mul (hf.comp folded_cont))

theorem expected_add (ht : 0 < t) (hf : Continuous f) (hg : Continuous g) :
    G.expected t (fun x => f x + g x) = G.expected t f + G.expected t g := by
  simp only [expected_eq,mul_add]
  exact integral_add (G.law_integrable ht hf) (G.law_integrable ht hg)

theorem expected_sub (ht : 0 < t) (hf : Continuous f) (hg : Continuous g) :
    G.expected t (fun x => f x - g x) = G.expected t f - G.expected t g := by
  simp only [expected_eq,mul_sub]
  exact integral_sub (G.law_integrable ht hf) (G.law_integrable ht hg)

theorem expected_mono (ht : 0 < t) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Icc (0 : Coord r) 1, |f x| ≤ g x) :
    |G.expected t f| ≤ G.expected t g := by
  rw [expected_eq,expected_eq,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (G.law_integrable ht hf).norm
    (G.law_integrable ht hg) ?_)
  intro u
  simp only [norm_mul,Real.norm_of_nonneg (G.law_nn ht _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _ (folded_mem u)) (G.law_nn ht _)

def loss (x : Coord r) := ∑ i, (1 - x i)

@[fun_prop] theorem loss_cont : Continuous (@loss r) := by unfold loss; fun_prop

theorem loss_dist {x : Coord r} (hx : x ≤ 1) : dist x 1 ≤ loss x := by
  have hn (i) : 0 ≤ 1 - x i := sub_nonneg.mpr (hx i)
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (show 0 ≤ loss x from sum_nonneg (fun i _ => hn i))).mpr ?_
  intro i
  rw [Pi.sub_apply,Pi.one_apply,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (hn i)]
  exact single_le_sum (f := fun j => 1 - x j) (fun j _ => hn j) (mem_univ i)

theorem loss_limit (r : ℕ) : Tendsto (fun t => G.expected (r := r) t loss) (𝓝[>] 0) (𝓝 0) := by
  cases r with
  | zero => simp [expected_eq,loss]
  | succ r =>
    have hh := (tendsto_const_nhds (x := ((r+1:ℕ):ℝ))).sub (G.source_schur (@oneBox (r+1)))
    rw [schur_box] at hh
    simp only [Pi.one_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_self] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have he : (@loss (r+1)) = fun x : Coord (r+1) => (↑(r+1:ℕ):ℝ) - schur oneBox x := by
      funext x
      simp [loss,schur_box,sum_sub_distrib]
    rw [he,G.expected_sub ht continuous_const (schur_continuous _),G.expected_const _ ht]


theorem source_bound (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : Coord r) 1, |f x - f 1| ≤ ε + c * loss x := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : Coord r)) (b := 1)).exists_bound_of_continuousOn
    (f := fun x => f x - f 1) (by fun_prop)
  obtain ⟨d,hd,hh⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 1)) ε he
  refine ⟨|M|/d,fun x hx => ?_⟩
  have hl := loss_dist hx.2
  rw [← Real.dist_eq]
  rcases lt_or_ge (dist x 1) d with h|h
  · exact (hh h).le.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (dist_nonneg.trans hl)))
  refine le_trans ?_ (le_add_of_nonneg_left he.le)
  calc
    _ ≤ M := by rw [dist_eq_norm]; exact hM _ hx
    _ ≤ |M| := le_abs_self _
    _ = |M| / d * d := (div_mul_cancel₀ _ hd.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans hl) (by positivity)

theorem point_source (hf : Continuous f) :
    Tendsto (fun t => G.expected t f) (𝓝[>] 0) (𝓝 (f 1)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨c,hc⟩ := source_bound hf (half_pos he)
  have hl := (G.loss_limit r).const_mul c
  rw [mul_zero] at hl
  filter_upwards [self_mem_nhdsWithin,hl.eventually (gt_mem_nhds (half_pos he))]
    with t (ht : 0 < t) (h : c * G.expected (r := r) t loss < ε/2)
  have h' := G.expected_mono ht (f := fun x => f x - f 1) (g := fun x => ε/2 + c * loss x)
    (by fun_prop) (by fun_prop) hc
  rw [G.expected_sub ht hf continuous_const,G.expected_const _ ht,
    G.expected_add ht continuous_const (show Continuous (fun x : Coord r => c * loss x)
      by fun_prop),G.expected_const _ ht,G.expected_mul] at h'
  rw [Real.dist_eq]
  linarith
end Family
end
end HeatKernel.ClassicalGroups
