/-
A compactness estimate for nonnegative densities of mass one. They
may grow at the pole. Away from the zero set of the test function
we use only locally uniform decay, with no specified rate.
-/
import FirstFoot.TorusSource

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

variable {W : ℝ → Vec n → ℝ} {g : Vec n → ℂ}

theorem concentration_bound (hp : ∀ s, 0 < s → ∀ x, 0 ≤ W s x)
    (hc : Continuous g) (hd : ∀ x ∈ box n, g x = 0 ∨
      Tendsto (fun p : ℝ × Vec n => W p.1 p.2) ((𝓝[>] 0) ×ˢ 𝓝 x) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ box n, ‖(W s x:ℂ)*g x‖ ≤ ε*(W s x+1) := by
  let P := fun p : ℝ × Vec n => ‖(W p.1 p.2:ℂ)*g p.2‖ ≤ ε*(W p.1 p.2+1)
  have hk : IsCompact (box n) := isCompact_Icc
  have h : ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝ˢ (box n), P p := by
    refine hk.mem_prod_nhdsSet_of_forall ?_
    intro x hx
    have ht : ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x, 0 ≤ W p.1 p.2 := by
      filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hs
      exact hp p.1 hs p.2
    have hg : Tendsto (fun p : ℝ × Vec n => ‖g p.2‖)
        ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 x) (𝓝 ‖g x‖) := (hc.norm.tendsto _).comp tendsto_snd
    rcases hd x hx with hx|hx
    · rw [hx,norm_zero] at hg
      filter_upwards [ht,hg.eventually (gt_mem_nhds he)] with p hw hg'
      unfold P
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hg') hw]
    · have hh := hx.mul hg
      rw [zero_mul] at hh
      filter_upwards [ht,hh.eventually (gt_mem_nhds he)] with p hw hl
      unfold P
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
      nlinarith [mul_nonneg he.le hw]
  exact h.curry.mono fun _ hs => hs.self_of_nhdsSet

theorem concentration (hw : ∀ s, 0 < s → Continuous (W s))
    (hp : ∀ s, 0 < s → ∀ x, 0 ≤ W s x)
    (hm : ∀ s, 0 < s → (∫ x, W s x ∂cube n) = 1)
    (hc : Continuous g) (hd : ∀ x ∈ box n, g x = 0 ∨
      Tendsto (fun p : ℝ × Vec n => W p.1 p.2) ((𝓝[>] 0) ×ˢ 𝓝 x) (𝓝 0)) :
    Tendsto (fun s => ∫ x, (W s x:ℂ)*g x ∂cube n) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [self_mem_nhdsWithin,concentration_bound hp hc hd
    (show 0 < ε/4 by positivity)] with s hs h
  rw [dist_zero_right]
  have hi := cube_int (hw s hs)
  have hb := norm_integral_le_of_norm_le
    (f := fun x => (W s x:ℂ)*g x)
    ((hi.add (integrable_const (1:ℝ))).const_mul (ε/4))
    ((cube_ae n).mono h)
  simp only [Pi.add_apply,integral_const_mul,integral_add hi (integrable_const _),
    hm s hs,integral_const,probReal_univ,one_smul] at hb
  linarith

end
end HeatKernel.FirstFoot.Geometric
