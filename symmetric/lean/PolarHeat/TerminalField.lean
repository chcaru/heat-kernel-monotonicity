/-
From pointwise remainder bounds to integrated moments. No assumption on the covariance of a singular density.
-/
import PolarHeat.SteinTest

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section


open MeasureTheory

variable {X : Type} [TopologicalSpace X]



variable {E : Average X} {p : Coordinates X} {s : Slice X} {D ε t τ A a b L : ℝ}

def remainder (p : Coordinates X) (s : Slice X) (ε t τ a b L : ℝ) : C(X,ℝ) :=
  p.diagonal s t ε - (L+τ*a) • s.mass - b • p.linear s

/-- All errors after Gaussian multiplication. The last summand
also covers the part outside the regular neighborhood. -/
structure Envelope (p : Coordinates X) (s : Slice X) (t ε τ a b L A M : ℝ) : Prop where
  correction : ∀ x, |p.adjust s x| ≤ A*s.mass x
  radial : ∀ x, p.radialError s ε ((1-ε)*t) x ≤ s.mass x + ε*t*M
  jet : ∀ x, |remainder p s ε t τ a b L x| ≤
    A*(ε*τ*s.mass x+p.shift ε x*s.mass x)+ε*t*M

lemma jet_bound {M : ℝ} (h : Envelope p s t ε τ a b L A M) (E : Average X) :
    |E.val (remainder p s ε t τ a b L)| ≤
    A*(ε*τ*E.val s.mass + E.val (p.shift ε * s.mass))+ε*t*M := by
  have hv : |E.val (remainder p s ε t τ a b L)| ≤
      A*E.val ((ε*τ) • s.mass + p.shift ε * s.mass) + ε*t*M := by
    apply E.weighted
    simpa only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      smul_eq_mul] using h.jet
  simpa only [map_add,map_smul,smul_eq_mul] using hv

lemma second_bound {M : ℝ} (h : Envelope p s t ε τ a b L A M)
    (hs : Stein E p s (ε*t) D) (he : 0 < ε) (he' : ε < 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hi : 0 < E.val s.mass) (hm : M ≤ 2*E.val s.mass) (hd : 0 ≤ D) :
    E.val (p.shift ε * s.mass) ≤ 2*(D+3)*(ε*t)*E.val s.mass := by
  have hr : E.val (p.radialError s ε ((1-ε)*t)) ≤ 3*E.val s.mass := by
    have hu : ε*t ≤ 1 := mul_le_one₀ he'.le ht.le ht'
    have hh := E.upper (f := p.radialError s ε ((1-ε)*t)) (g := s.mass)
      (a := 1) (b := ε*t*M) (fun x => by simpa using h.radial x)
    have hb := mul_le_mul_of_nonneg_left hm (mul_pos he ht).le
    linarith only [hh,hb,mul_le_mul_of_nonneg_right hu hi.le]
  have hv := sub_pos.mpr he'
  refine (hs.second he he' ht).trans ?_
  calc
    _ ≤ 2*ε*((1-ε)*t)*(D*E.val s.mass + 3*E.val s.mass) := by gcongr
    _ ≤ 2*ε*(1*t)*(D*E.val s.mass + 3*E.val s.mass) := by gcongr; linarith
    _ = _ := by ring
end
end PolarHeat.Face
