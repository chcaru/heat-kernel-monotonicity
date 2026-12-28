/-
The full per-interval test, including the center energy payment and strict Fourier criterion.
-/
import ClassicalGroups.CovarianceTest

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

structure Line where
  W : Window
  P : Profile
  r : RatPoint
  v : RatPoint
  B : RatPoint
  z : RatPoint
  w : RatPoint
  d : RatPoint

namespace Line

def finish (L : Line) :=
  (0:RatPoint).le L.d && (0:RatPoint).lt L.w &&
  ((fixed 266000-L.d)*L.W.u).le (fixed 499000*(1+L.v)) &&
  L.r.le ((fixed 900000*L.z-L.w)*(2*L.W.l*↑L.W.N)) &&
  (L.r*(L.w+L.d)+4*L.P.mid.A*L.B*L.w).lt L.w

def ok (L : Line) :=
  L.W.test L.z && L.P.check L.W && L.P.limits L.r L.v L.B && L.finish

variable {L : Line}

theorem payment {z r w : ℝ} {W : Window} (h : Inside W n t)
    (hl : 0 < W.l.value) (hz : z ≤ n*exp (-(n*t))) (hr : fraction n t ≤ r)
    (he : r ≤ (0.9*z-w)*(2*W.l.value*W.N)) (hm : MoveBound n t) :
    w ≤ C n t/(n:ℝ)^2 := by
  have hn : 0 < n := by have := h.dim;omega
  have ht := h.pos
  have hN := h.natural
  have hp : 0 < 0.9*z-w := pos_of_mul_pos_left (((fraction_pos hn ht).trans_le hr).trans_le he)
    (by positivity)
  have hh : fraction n t/(2*(n*t)*n) ≤ 0.9*z-w := by
    rw [div_le_iff₀ (by positivity)]
    apply (hr.trans he).trans
    have := h.lower
    have : (W.N:ℝ) ≤ n := by exact_mod_cast h.count
    gcongr
  apply le_trans _ hm
  linarith only [hh,hz]

theorem applies (H : L.ok = true) (b : Fin n) (h : InBand n t)
    (hl : L.W.l.value ≤ n*t) (hu : n*t ≤ L.W.u.value)
    (hm : MoveBound n t) (hr : Translated (n+1) t) :
    deriv (ShortTime.F b) t < 0 := by
  simp only [ok,Bool.and_eq_true] at H
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := H
  obtain ⟨hi,hz⟩ := Window.fit ha h hl hu
  have he := Profile.estimates hb hc hi
  simp only [finish,Bool.and_eq_true,le_true,lt_true,value_mul,value_sub,value_add,
    value_nat,lit0,lit1,lit2,lit4] at hd
  obtain ⟨⟨⟨⟨hd,hw⟩,hf⟩,hg⟩,hh⟩ := hd
  rw [show (fixed 900000).value = 0.9 by rw [fixed_eq];norm_num] at hg
  rw [show (fixed 266000).value = 0.266 by rw [fixed_eq];norm_num,
    show (fixed 499000).value = 0.499 by rw [fixed_eq];norm_num] at hf
  have hp : 0 < L.W.l.value := by
    simp only [Window.test,Bool.and_eq_true] at ha
    rw [← lit0,← lt_true]
    exact ha.1.1.1.1.2
  refine he.negative h.1 b hi.pos hr hd hw (payment hi hp hz he.rv hg hm) ?_ hh
  rcases le_total 0 (0.266-L.d.value) with h0|h0
  · exact (mul_le_mul_of_nonneg_left hu h0).trans hf
  exact (mul_nonpos_of_nonpos_of_nonneg h0 (hp.le.trans hl)).trans (by
    have := he.vp;positivity)

end Line
end
end HeatKernel.FirstFoot.Ensemble
