/-
Finite linear combinations of modes admit classical heat evolutions
continuous up to time zero. At the identity their values agree with
the spectral density functional.
-/
import MatrixHeat.Maximum
import MatrixHeat.Sample

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

inductive Test (hn : 0 < n) : (Mat n → ℂ) → Prop where
  | zero : Test hn (fun _ => 0)
  | mode (p : Fin n → ℤ) : Test hn (chi hn p)
  | add {G H} : Test hn G → Test hn H → Test hn (fun M => G M + H M)
  | scale {G} (c : ℂ) : Test hn G → Test hn (fun M => c * G M)

variable {hn : 0 < n} {G H : Mat n → ℂ}

theorem Test.smooth (h : Test hn G) : ContDiff ℝ 2 G := by
  induction h with
  | zero => exact contDiff_const
  | mode p => exact chi_real_smooth hn p
  | add _ _ hg hh => exact hg.add hh
  | scale _ _ hg => exact contDiff_const.mul hg

theorem Test.cyclic (h : Test hn G) : Cyclic G := by
  induction h with
  | zero => exact fun _ _ => rfl
  | mode p => exact chi_mul hn p
  | add _ _ hg hh => exact fun M N => congrArg₂ (· + ·) (hg M N) (hh M N)
  | scale c _ hg => exact fun M N => congrArg (c * ·) (hg M N)

def evolve (hn : 0 < n) (p : Fin n → ℤ) (t : ℝ) (M : Mat n) : ℂ :=
  (Real.exp (-t * casimir p):ℂ) * chi hn p M

theorem evolve_solution (b : Fin n) (p : Fin n → ℤ) : Solution b (evolve hn p) := by
  have hg := chi_real_smooth hn p
  refine ⟨?_,fun _ => contDiff_const.mul hg,?_⟩
  · exact (Complex.continuous_ofReal.comp
      ((continuous_fst.neg.mul continuous_const).rexp)).mul (hg.continuous.comp continuous_snd)
  intro t _ g
  have he := (((hasDerivAt_id' t).neg.mul_const (casimir p)).exp.ofReal_comp).mul_const
    (chi hn p g.val)
  refine he.congr_deriv ?_
  unfold evolve
  rw [laplace_mul b _ hg,chi_eigen]
  simp only [Pi.neg_apply,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem Test.solves (b : Fin n) (h : Test hn G) :
    ∃ W : ℝ → Mat n → ℂ, Solution b W ∧ W 0 = G ∧
      ∀ t, 0 < t → W t 1 = sample b t G := by
  induction h with
  | zero =>
    refine ⟨fun _ _ => 0,⟨continuous_const,fun _ => contDiff_const,?_⟩,rfl,?_⟩
    · intros
      rw [laplace_zero]
      exact hasDerivAt_const _ _
    · intros
      simp [sample]
  | mode p =>
    refine ⟨evolve hn p,evolve_solution b p,?_,?_⟩
    · ext M
      simp [evolve]
    · intro t ht
      rw [sample_mode hn b ht,evolve,chi_id,weight,mul_comm]
  | add hg hh h1 h2 =>
    obtain ⟨V,hv,hv0,hvs⟩ := h1
    obtain ⟨W,hw,hw0,hws⟩ := h2
    refine ⟨fun t M => V t M + W t M,⟨hv.continuous.add hw.continuous,
      fun t => (hv.smooth t).add (hw.smooth t),?_⟩,?_,?_⟩
    · intro t ht g
      rw [laplace_add b (hv.smooth t) (hw.smooth t)]
      exact (hv.heat t ht g).add (hw.heat t ht g)
    · simp only [hv0,hw0]
    · intro t ht
      simp only [hvs t ht,hws t ht,sample_add b ht hg.smooth.continuous hh.smooth.continuous]
  | scale c _ h1 =>
    obtain ⟨W,hw,hw0,hws⟩ := h1
    refine ⟨fun t M => c * W t M,⟨continuous_const.mul hw.continuous,
      fun t => contDiff_const.mul (hw.smooth t),?_⟩,?_,?_⟩
    · intro t ht g
      rw [laplace_mul b _ (hw.smooth t)]
      exact (hw.heat t ht g).const_mul c
    · simp only [hw0]
    · intro t ht
      simp only [hws t ht,sample_mul]

theorem Test.nonneg (b : Fin n) (h : Test hn G) (hg : ∀ g : SU n, 0 ≤ (G g.val).re)
    (ht : 0 < t) : 0 ≤ (sample b t G).re := by
  obtain ⟨W,hw,rfl,hs⟩ := h.solves b
  rw [← hs t ht]
  exact hw.nonneg hg ht 1

theorem Test.initial (b : Fin n) (h : Test hn G) :
    Tendsto (fun t => sample b t G) (𝓝[>] 0) (𝓝 (G 1)) := by
  obtain ⟨W,hw,rfl,hs⟩ := h.solves b
  have hc : Continuous (fun r => W r 1) := hw.continuous.comp (continuous_id.prodMk continuous_const)
  refine (hc.continuousAt.continuousWithinAt : Tendsto (fun r => W r 1) (𝓝[>] 0) (𝓝 (W 0 1))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hs t ht

end
end HeatKernel.FirstFoot.MatrixHeat
