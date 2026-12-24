/-
The reduction applied to an actual trajectory and logarithmic field.
The external coefficient, phase and contour data are explicit hypotheses.
-/
import FirstFoot.Dynamics

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

theorem periodic_index {n : ℕ} {f : ℤ → ℝ} (hn : 0 < n)
    (hp : Function.Periodic f (n:ℤ)) (i : ℤ) : f ((i%n).toNat) = f i := by
  have he := hp.zsmul (i/n) (i%n)
  rw [zsmul_eq_mul, Int.cast_id, mul_comm (i/(n:ℤ)),
    show i % (n:ℤ)+n*(i/n) = i by rw [Int.emod_def]; ring] at he
  rw [Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))]
  exact he.symm

namespace Motion

variable {n : ℕ} (m : Motion n) {T : ℝ} {g h : ℤ → ℝ}

theorem velocity_shift (ht : 0 < T) (i : ℤ) :
    m.v T (i+n) = m.v T i + 2 := by
  have h := (m.velocity i T ht).fun_add ((hasDerivAt_id' T).const_mul 2)
  rw [mul_one] at h
  refine (m.velocity (i+n) T ht).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds ht] with t ht'
  exact (m.row t ht').shift i

theorem u_periodic (ht : 0 < T) : Function.Periodic (m.u T) (n:ℤ) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := m.degree; omega)
  intro i
  rw [u, u, m.velocity_shift ht]
  unfold baseSpeed
  push_cast
  field_simp
  ring

theorem residual_mod (ht : 0 < T) (hg : Field signedBose (m.X T) (correction g))
    (i : ℤ) :
    m.residual T g (i%n).toNat = m.u T i / 2 + correction g i / n := by
  have hn : 0 < n := by have := m.degree; omega
  rw [residual, periodic_index hn (m.u_periodic ht),
    periodic_index hn (f := correction g) (hg.periodic (m.row T ht))]

theorem adjacent (ht : 0 < T) (hg : Field signedBose (m.X T) (correction g))
    (hd : ∀ i, m.v T i / 2 = g i + foot n - h i) (i : ℤ) :
    h i - 1 = ((n:ℝ)-1)/n * (g i-1) - m.residual T g (i%n).toNat := by
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast m.degree
  have hn : (0:ℝ) < n := by linarith
  have hn1 : (0:ℝ) < n-1 := by linarith
  rw [m.residual_mod ht hg]
  have he : h i = g i + foot n - m.v T i / 2 := by linarith only [hd i]
  rw [he, correction, u, baseSpeed, foot]
  field_simp
  ring

end Motion

open MeasureTheory

/-- The all-time strict sign under the coefficient identities and analytic
inputs from Sections 1–6. No order of zeros other than strict label
ordering, no velocity signs, and no degree-dependent inequalities are inputs. -/
theorem mean_of_motion {n : ℕ} (m : Motion n) {T : ℝ} (ht : 0 < T)
    {cdf d h g : ℤ → ℝ} {η H V : ℝ}
    (hg : Field signedBose (m.X T) (correction g))
    (hd : ∀ i, m.v T i / 2 = g i + foot n - h i)
    (htail : Summable fun i : ℤ => (if 0 ≤ i then (1:ℝ) else 0) - cdf i)
    (hmix : HasSum (fun i => d i * (h i - 1)) (tailMean cdf - 1 - η * H))
    (hreg : HasSum (fun i => d i * (g i - 1)) (-η/2 * (H + V)))
    (hη : 0 < η) (hH : H < 0) (hV : 0 < V)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (K : Ω → ℝ → ℝ)
    (hx : ∀ᵐ z ∂μ, InStrip n T (fun i : ℕ => m.X T i) (x z))
    (hk : ∀ᵐ z ∂μ, RatioKernel T (K z))
    (harc : HasSum (fun i : ℤ => d i * m.residual T g (i%n).toNat)
      (∫ z, ∑ i ∈ range n, K z (m.X T i - x z) * m.residual T g i ∂μ)) :
    tailMean cdf < 1 :=
  mean_lt_one_of_inputs μ x K (m.sites ht) (m.signs ht hg) hx hk (m.control ht hg)
    ⟨htail, hmix, hreg, m.adjacent ht hg hd⟩ hη hH hV harc

end
end HeatKernel.FirstFoot
