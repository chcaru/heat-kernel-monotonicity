/-
A positive lower bound for the full differential sign functional.
-/
import ClassicalGroups.ErrorTransport

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

variable {f g : ℝ → ℝ} {p : Plan} {Q : ℤ} {cs : Rows} {h : ℕ}

theorem score_add (n u : ℝ) (h : DifferentiableAt ℝ f T) (h' : DifferentiableAt ℝ g T) :
    score n u (f+g) T = score n u f T + score n u g T := by
  rw [score,Pi.add_apply,deriv_add h h',score,score]
  ring

theorem check_add (n u : ℝ) (h : Differentiable ℝ f) (hh : Differentiable ℝ (deriv f))
    (h' : DifferentiableAt ℝ g T) (hh' : DifferentiableAt ℝ (deriv g) T)
    (ha : ∀ᶠ x in 𝓝 T, DifferentiableAt ℝ g x) :
    check n u (f+g) T = check n u f T + check n u g T := by
  have e : deriv (f+g) =ᶠ[𝓝 T] deriv f + deriv g := by
    filter_upwards [ha] with x hx
    exact deriv_add (h x) hx
  rw [check_eq _ _ ((h T).add h') (by exact ((hh T).add hh').congr_of_eventuallyEq e),
    check_eq _ _ (h T) (hh T),check_eq _ _ h' hh',e.deriv_eq,deriv_add (hh T) hh',
    e.eq_of_nhds,Pi.add_apply,Pi.add_apply]
  unfold evaluated
  ring

def actual (m h : ℕ) (T : ℝ) := EdgeJets.amp m T h

theorem split_series (hp : p.represents h cs) :
    actual p.m h = estimate p.m h cs + err p.m h cs :=
  funext (amp_eq hp)

theorem smooth_tail (hp : p.represents h cs) (hu : reserves p.m p.R = true)
    (ht : (p.dimension:ℝ) ≤ T) :
    ∀ᶠ x in 𝓝 T, DifferentiableAt ℝ (err p.m h cs) x := by
  have hh := tail_bound hp hu ht
  filter_upwards [Complex.continuous_ofReal.continuousAt (x:=T)
    (Metric.ball_mem_nhds (T:ℂ) (by positivity : (0:ℝ) < 1/32))] with x hx
  exact (hh.1.differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasDerivAt.real_of_complex.differentiableAt

theorem controls (hp : p.represents h cs) (hu : reserves p.m p.R = true)
    (ht : (p.dimension:ℝ) ≤ T) : Controlled p.dimension (err p.m h cs) T := by
  obtain ⟨a,b,c,d,e⟩ := err_bound hp hu ht
  exact ⟨b.differentiableAt,c.differentiableAt,a,d,e⟩

theorem span_of (hu : reserves p.m p.R = true) (ht : (p.dimension:ℝ) ≤ T) :
    Span p.dimension T := by
  obtain ⟨hn,hc,_⟩ := allowed hu
  refine ⟨?_,?_,ht⟩ <;> unfold Plan.dimension <;> exact_mod_cast (by omega)

theorem lower (hp : p.represents 0 cs) (hu : reserves p.m p.R = true)
    (hf : fair p.dimension Q = true) (ha : signTest p.m (weight p.m 0) Q cs = true)
    (ht : (p.dimension:ℝ) ≤ T) :
    0 < check p.dimension (π^2) (actual p.m 0) T := by
  have e := controls hp hu ht
  obtain ⟨hd,hdd⟩ := estimated_diff p.m 0 cs
  have hb : 1/2 ≤ check p.dimension (π^2) (estimate p.m 0 cs) T := by
    have hh : (p.dimension:ℝ) = p.m+1 := by simp [Plan.dimension]
    rw [hh]
    exact finite_bound (weight_pos (Plan.budget_ok hp.2.1).2.1) hf ha (by rwa [← hh])
  rw [split_series hp,check_add _ _ hd hdd e.smooth e.twice (smooth_tail hp hu ht)]
  linarith [(abs_le.mp (e.check_small (span_of hu ht))).1]
end
end HeatKernel.FirstFoot.CentralCheck
