/-
Verify the rational bounds on the two moments and the Fourier tail at the center of the profile.
-/
import ClassicalGroups.SiteShape

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

def capTest (U x y r : RatPoint) :=
  ((U*(1-2*x)).le r && ((1-y)^2*(r+U*x)*(1-x)).le r) ||
   ((0:RatPoint).lt U && ((1-y)^2*(U+r)^2).le (4*U*r))

theorem cap_ok {U x y r : RatPoint} (h : capTest U x y r = true) :
    Caps U.value x.value y.value r.value := by
  simpa only [Caps,capTest,Bool.and_eq_true,Bool.or_eq_true,lt_true,le_true,value_add,value_mul,
    value_sub,value_pow,lit0,lit1,lit2,lit4] using h

def Profile.limits (P : Profile) (r v B : RatPoint) :=
  (0:RatPoint).le r && capTest P.mid.U P.x P.y r &&
  (0:RatPoint).le v && (v.le 0 || ((1-P.y)*v).le (P.near.a*P.y-P.near.D)) &&
  (0:RatPoint).le B && (2*B).le 1 && (4*P.mid.q^4+10*P.mid.q^9).le (B*(1+2*P.mid.q^4))

structure Estimates (n : ℕ) (t A q r v B : ℝ) : Prop where
  up : rate n t ≤ A
  lo : exp (-rate n t) ≤ q
  qsmall : q ≤ 0.6
  major : band q ≤ B*(1+2*q^4)
  nonneg : 0 ≤ B
  loss : 2*B ≤ 1
  rv : fraction n t ≤ r
  vv : 1+v ≤ opposite (n-1) t
  vp : 0 ≤ v

theorem Profile.estimates {P : Profile} {W : Window} {r v B : RatPoint}
    (hc : P.check W = true) (hs : P.limits r v B = true) (h : Inside W n t) :
    Estimates n t P.mid.A.value P.mid.q.value r.value v.value B.value := by
  have hn := h.dim
  obtain ⟨hx,hy,hz⟩ := three hc h
  simp only [check,Bool.and_eq_true] at hc
  have hc' := (Site.fit hc.1.1.1).window
  have hb := (Site.at_rate hc' h (j := n) (by omega) (by omega) (by omega)).1
  have he := Site.fit hc.1.1.2
  obtain ⟨hf,hg⟩ := Site.at_rate he.window h (j := n-1) (by omega) (by omega) (by omega)
  simp only [limits,Bool.and_eq_true,Bool.or_eq_true,le_true,value_add,value_mul,value_sub,
    value_pow,lit0,lit1,lit2,lit4,lit10] at hs
  obtain ⟨⟨⟨⟨⟨⟨hr,hr'⟩,hv⟩,hv'⟩,ha⟩,hd⟩,hh⟩ := hs
  refine ⟨hb.speed,hb.kernel,hb.small,hh,ha,hd,?_,?_,hv⟩
  · exact Bounds.center (by omega) h.pos hb hx hy hz he.pos.le (cap_ok hr') hr
  exact Bounds.neighbor (by omega) h.pos hf hy he.pos.le hg hv
    (hv'.imp_left fun hl => le_antisymm hl hv)
end
end HeatKernel.FirstFoot.Ensemble
