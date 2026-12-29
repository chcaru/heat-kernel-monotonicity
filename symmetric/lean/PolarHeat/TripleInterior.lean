/-
An open star-shaped set along each nonzero ray used for B3. No artificial lower bound on the distance from its walls.
-/
import PolarHeat.CotangentLaw

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Triple
noncomputable section


variable {x y z C : ℝ} {p : ℝ → ℝ}



structure Interior (x y z : ℝ) : Prop where
  a : active x
  b : active y
  c : active z
  d : active (x-y)
  e : active (x+y)
  f : active (x-z)
  g : active (x+z)
  h : active (y-z)
  i : active (y+z)

lemma Interior.cycle (h : Interior x y z) : Interior y z x := by
  refine ⟨h.b,h.c,h.a,h.h,h.i,?_,?_,?_,?_⟩
  · simpa using h.d.neg
  · rw [add_comm];exact h.e
  · simpa using h.f.neg
  · rw [add_comm];exact h.g

lemma Interior.shrink {t : ℝ} (h : Interior x y z) (ht : 0 < t) (ht' : t ≤ 1) :
    Interior (t*x) (t*y) (t*z) := by
  constructor <;> (try simp only [← mul_sub,← mul_add]) <;>
    apply active.shrink _ ht ht' <;>
    first | exact h.a | exact h.b | exact h.c | exact h.d | exact h.e |
      exact h.f | exact h.g | exact h.h | exact h.i

lemma Interior.near {α : Type} {l : Filter α} {u v w : α → ℝ} (h : Interior x y z)
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) (hw : Tendsto w l (𝓝 z)) :
    ∀ᶠ s in l, Interior (u s) (v s) (w s) := by
  filter_upwards [hu.eventually h.a.near,hv.eventually h.b.near,hw.eventually h.c.near,
    (hu.sub hv).eventually h.d.near,(hu.add hv).eventually h.e.near,
    (hu.sub hw).eventually h.f.near,(hu.add hw).eventually h.g.near,
    (hv.sub hw).eventually h.h.near,(hv.add hw).eventually h.i.near] with t a b c d e f g h i
  exact ⟨a,b,c,d,e,f,g,h,i⟩

lemma Law.sub (hp : Law p C) (hx : active x) (hy : active y) (hz : active (x-y)) :
    (p x-p y)*p (x-y)+p x*p y = -C := by
  rw [sub_eq_add_neg] at hz
  simpa only [sub_eq_add_neg,hp.odd,mul_neg,neg_neg] using hp.add hx hy.neg hz

def longs (p : ℝ → ℝ) (x y z : ℝ) :=
  p (x-y)+p (x+y)+p (x-z)+p (x+z)+p (y-z)+p (y+z)

def slope (p : ℝ → ℝ) (x y z : ℝ) :=
  p x + (p (x-y)+p (x+y)+p (x-z)+p (x+z))/2

def trace (p : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  p x + p y + p z + longs p x y z
end
end PolarHeat.ClassicalType.Triple
