/-
Validation of the cubic certificate for each interior and endpoint site.
-/
import ClassicalGroups.RateWindow

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

def Site.shape (S : Site) (W : Window) (i : ℕ) (x l r : RatPoint) :=
  S.window W i && S.cubicTest x &&
  (0:RatPoint).lt x && x.lt 1 && (0:RatPoint).le S.k && (S.k*x).le 1 &&
  (2*S.k*x).le (l+r)

structure SiteFit (S : Site) (W : Window) (i : ℕ) (x l r : RatPoint) : Prop where
  window : S.window W i = true
  pos : 0 < x.value
  left : ∀ j n t, Inside W n t → 0 < j → j ≤ n+i → n ≤ j+i →
    Compares j t x.value l.value r.value
  right : ∀ j n t, Inside W n t → 0 < j → j ≤ n+i → n ≤ j+i →
    Compares j t x.value r.value l.value

theorem Site.fit {S : Site} {W : Window} {i : ℕ} {x l r : RatPoint}
    (H : S.shape W i x l r = true) : SiteFit S W i x l r := by
  simp only [shape,Bool.and_eq_true,le_true,lt_true,value_mul,value_add,lit0,lit1,lit2] at H
  obtain ⟨⟨⟨⟨⟨⟨hw,hc⟩,hp⟩,hx⟩,hk⟩,hk'⟩,hl⟩ := H
  refine ⟨hw,hp,?_,?_⟩
  · intro j n t h hj h1 h2
    exact Bounds.compares hj h.pos (Site.at_rate hw h hj h1 h2).1 hx hk hk' hl (S.cubic_ok x hc)
  intro j n t h hj h1 h2
  rw [add_comm] at hl
  exact Bounds.compares hj h.pos (Site.at_rate hw h hj h1 h2).1 hx hk hk' hl (S.cubic_ok x hc)

structure Profile where
  x : RatPoint
  y : RatPoint
  u : RatPoint
  v : RatPoint
  mid : Site
  near : Site
  next : Site
  tip : Site

def Profile.check (P : Profile) (W : Window) :=
  P.mid.shape W 0 P.x P.y P.y && P.near.shape W 1 P.y P.x P.u &&
  P.next.shape W 2 P.u P.y P.v && P.tip.shape W 3 P.v P.u 0

set_option maxHeartbeats 400000 in
theorem Profile.three {W : Window} {P : Profile} (H : P.check W = true) (h : Inside W n t) :
    P.x.value ≤ gap n t ∧ P.y.value ≤ gap (n-1) t ∧ P.y.value ≤ gap (n+1) t := by
  simp only [check,Bool.and_eq_true] at H
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := H
  have a := Site.fit h0
  have b := Site.fit h1
  have c := Site.fit h2
  have d := Site.fit h3
  have hn := h.dim
  have hl := d.right (n-3) n t h (by omega) (by omega) (by omega)
  have hr := d.left (n+3) n t h (by omega) (by omega) (by omega)
  rw [lit0] at hl hr
  refine seven hn h.pos a.pos b.pos c.pos d.pos hl
    (c.right _ _ _ h ?_ ?_ ?_) (b.right _ _ _ h ?_ ?_ ?_) (a.left _ _ _ h ?_ ?_ ?_)
    (b.left _ _ _ h ?_ ?_ ?_) (c.left _ _ _ h ?_ ?_ ?_) hr <;> omega
end
end HeatKernel.FirstFoot.Ensemble
