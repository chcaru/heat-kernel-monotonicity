/-
Arithmetic checks for a single relative comparison.
-/
import ClassicalGroups.AsymmetricBox

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip
variable {F : Strip} {j k d : ℕ}

def sharpTest (F : Strip) (s : Site) (k d : ℕ) :=
  goodAt s k d F.L F && goodAt s k d F.R F && (0:RatPoint).le s.a && (0:RatPoint).le s.A &&
  (1:RatPoint).le (s.q * low s.a) && s.q.le (frac 6 10) &&
  (4*s.A*(4*s.q^4+10*s.q^9)).le s.D &&
  (2*s.A+2*10*s.A*s.q^6-1).le s.U && (0:RatPoint).le s.U

theorem sharp_ok {s : Site} (h : Holds F n t) (hj : 0 < j) (he : j+d = n+k)
    (hs : F.sharpTest s k d = true) :
    Sharp j t s.A.value s.a.value s.q.value s.D.value s.U.value := by
  simp only [sharpTest,Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl,hu⟩,ha⟩,hA⟩,hq⟩,hq'⟩,hd⟩,ho⟩,hp⟩ := hs
  simp only [le_true,lit0,lit1,lit2,lit4,lit10,value_add,value_mul,value_sub,value_pow]
    at ha hA hq' hd ho hp
  obtain ⟨he1,he2⟩ := at_bound h hj he hl hu ha hA
  refine ⟨he2,he1,ha,q_of_low ha he1 hq,?_,hd,?_,hp⟩
  · rw [value_frac (by decide)] at hq'
    norm_num at hq'
    linarith
  rw [relativeCost]
  linarith

structure Node where
  x : RatPoint
  s : Site

def single (F : Strip) (k d : ℕ) (p : Node) (l r : RatPoint) :=
  F.sharpTest p.s k d && p.s.cubicTest p.x &&
  (0:RatPoint).lt p.x && p.x.lt 1 && (0:RatPoint).le p.s.k && (p.s.k*p.x).le 1 &&
  (2*p.s.k*p.x).le (l+r)

theorem single_ok {p : Node} {l r : RatPoint} (h : Holds F n t)
    (hj : 0 < j) (he : j+d = n+k) (hc : F.single k d p l r = true) :
    0 < p.x.value ∧ Compares j t p.x.value l.value r.value := by
  simp only [single,Bool.and_eq_true,lt_true,le_true,lit0,lit1,lit2,value_mul,value_add] at hc
  obtain ⟨⟨⟨⟨⟨⟨hh,hp⟩,hx⟩,hx'⟩,hk⟩,hk'⟩,hl⟩ := hc
  exact ⟨hx,Sharp.compares hj h.pos (sharp_ok h hj he hh) hx' hk hk' hl (p.s.cubic_ok p.x hp)⟩

end Strip
end
end HeatKernel.FirstFoot.Ensemble
