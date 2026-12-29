/-
Uniformly compare normalized logarithmic derivatives at two positive times.
-/
import PolarHeat.PairVelocity
import PolarHeat.LogLipschitz

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [FiniteDimensional ℝ V]

namespace Bridge

variable {c : ℝ → X} {u m : ℝ}

def logSpeed (K : ℝ → X → X → ℝ) (c : ℝ → X) (t s : ℝ) (a : X) :=
  4*t * deriv (fun r => K t a (c r)) s / K t a (c s)

omit [BorelSpace X] [IsProbabilityMeasure μ] [CompactSpace X] in
lemma logSpeed_deriv (k : Bridge.Semigroup μ K c) (ht : 0 < t) (s : ℝ) (a : X) :
    HasDerivAt (fun r => 4*t * log (K t a (c r))) (logSpeed K c t s a) s := by
  rw [logSpeed,mul_div_assoc]
  exact (((k.diff t ht a s).hasDerivAt).log (k.pos _ ht a _).ne').const_mul _

omit [BorelSpace X] [IsProbabilityMeasure μ] [CompactSpace X] in
lemma logSpeed_cont (p : LaplaceData μ K) (k : Bridge.Semigroup μ K c) (ht : 0 < t)
    (hc : Continuous c) : Continuous (fun z : ℝ × X => logSpeed K c t z.1 z.2) := by
  exact (continuous_const.mul (k.joint t ht)).div
    ((p.kernel.joint _ ht).comp (continuous_snd.prodMk (hc.comp continuous_fst)))
    (fun z => (k.pos _ ht z.2 _).ne')

lemma logSpeed_step (p : LaplaceData μ K) (D : RadialMetric R T) (q : CentralForm R L)
    (k : Bridge.Semigroup μ K c) (hc : Continuous c) {B : ℝ}
    (hb : ∀ s r, dist (c (s+r)) (c s) ≤ B * |r|) (ht : 0 < t) (hu : 0 < u)
    (h : ∀ v : V, ‖v‖ < r → ∃ A : V →L[ℝ] ℝ,
      HasFDerivAt (fun y => 4*t * log (onFlat T K t y) - 4*u * log (onFlat T K u y)) A v ∧
        ‖A‖ < m)
    (ha : dist (c s) a < r) :
    |logSpeed K c t s a - logSpeed K c u s a| ≤ m * B := by
  have hi : EquivariantPair (diffLog K t u) := by
    have hI := (p.canonical T.S M.joining).invariant
    intro e x y
    rw [diffLog,diffLog,hI e t ht,hI e u hu]
  let g (z) := logSpeed K c t s z - logSpeed K c u s z
  have hg : Continuous g :=
    ((logSpeed_cont p k ht hc).comp (continuous_const.prodMk continuous_id)).sub
      ((logSpeed_cont p k hu hc).comp (continuous_const.prodMk continuous_id))
  let f := fun r : ℝ => c (s+r)
  have hd (z : X) : HasDerivAt (fun r => diffLog K t u z (f r)) (g z) 0 := by
    have h₁ := (logSpeed_deriv k ht s z).sub (logSpeed_deriv k hu s z)
    have h₂ := h₁.comp_of_eq (0:ℝ) ((hasDerivAt_id' 0).const_add s) (by simp)
    rw [mul_one] at h₂
    exact h₂
  obtain ⟨C,hC,hl⟩ := diff_lipschitz p D ht hu
  obtain ⟨e,v,he,he',-,hn⟩ := D.based (c s) a
  have hf : f 0 = c s := by simp [f]
  have hs (y : ℝ) : dist (f y) (f 0) ≤ B * |y| := by rw [hf]; exact hb _ _
  have hv := hi.velocity D q e (he.trans hf.symm) (by unfold f; fun_prop) hs hd hg hC hl
    ((continuous_norm.continuousAt.eventually (gt_mem_nhds (hn.trans_lt ha))).mono
      (fun w hw => h _ hw))
  rw [he'] at hv
  exact hv

end Bridge
end
end PolarHeat
