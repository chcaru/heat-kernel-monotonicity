/-
Certifying a closed strip with a rational profile, a tangent and a convex weight.
-/
import ClassicalGroups.StripBill

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip
variable {F : Strip} {j k d : ℕ}

structure Certificate where
  P : Barrier
  B : Bill
  h : RatPoint
  z : RatPoint

namespace Certificate

def test (c : Certificate) :=
  let s := c.P.mid
  let x := c.P.x
  let y := c.P.y
  let b := c.B
  let L := c.z*b.c*(1-y)
  (1:RatPoint).le s.a && s.D.le (s.a*x) && (0:RatPoint).le c.h &&
  (0:RatPoint).le c.z && c.z.le 1 &&
  (b.w+(1-c.z)*b.v-c.z*b.c-fixed 497000*b.u).le c.h &&
  (L*(s.A-2-2*(s.A-1)*x)).le (c.h*s.a) &&
  (c.h*(1-s.a*x)+L*((1-x)*(1+(s.A-1)*x))).lt ((1-s.D)*b.w)

def ok (c : Certificate) (F : Strip) :=
  c.P.ok F && c.B.charges F c.P && c.B.funds F c.P && c.test

theorem sound {c : Certificate} (H : c.ok F = true) (h : Holds F n t) (b : Fin n) :
    deriv (ShortTime.F b) t < 0 := by
  simp only [ok,Bool.and_eq_true] at H
  obtain ⟨⟨⟨hp,hc⟩,hf⟩,he⟩ := H
  have hv := Barrier.data h hp
  have hh := Bill.verified h hv hc hf
  simp only [test,Bool.and_eq_true,le_true,lt_true,value_mul,value_add,value_sub,Bill.b497,
    lit0,lit1,lit2] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hd⟩,hl⟩,hz⟩,hz'⟩,hg⟩,ht⟩,hm⟩ := he
  exact Valid.negative (h.least.trans h.left) b h.pos hv.mid hv.x hv.y hh
    (h:=c.h.value) (z:=c.z.value) ⟨ha,hd,hl,⟨hz,hz'⟩,hg,ht,hm⟩

end Certificate

def Covers (l r : ℕ) (a b : ℝ) := ∀ {n : ℕ} {t : ℝ}, l ≤ n → n ≤ r →
  ∀ p : Fin n, 0 < t → a ≤ n*t → n*t ≤ b → deriv (ShortTime.F p) t < 0

theorem covered (F : Strip) (c : Certificate) (h : c.ok F = true) (hl : 2 ≤ F.L) :
    Covers F.L F.R F.lo.value F.hi.value :=
  fun h1 h2 b ht h3 h4 => Certificate.sound h ⟨h1,h2,hl,ht,h3,h4⟩ b

theorem Covers.join {l r : ℕ} {a b c : ℝ} (h : Covers l r a b) (h' : Covers l r b c) :
    Covers l r a c := by
  intro n t h1 h2 p ht ha hc
  rcases le_total (n*t) b with he|he
  · exact h h1 h2 p ht ha he
  exact h' h1 h2 p ht he hc

end Strip
end
end HeatKernel.FirstFoot.Ensemble
