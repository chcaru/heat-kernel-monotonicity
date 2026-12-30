/-
Smooth division through a wall by taking the ratio of two smooth chord integrals in the same transverse direction.
-/
import PolarHeat.MomentDivision

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v a b q : V} {e t : ℝ}

open Stratum
variable {f g : V → ℝ}

/-- Quotient filled in by the normal derivative ratio along a simple zero. -/
def filled (a : V) (f g : V → ℝ) (x : V) :=
  if g x = 0 then D a f x / D a g x else f x / g x

def chordSlope (a : V) (f : V → ℝ) (p : V → V) (y : V) :=
  Stratum.chord 0 (D a f) (p y) y

theorem chordSlope_smooth {p : V → V} (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (chordSlope a f p) :=
  (chord_smooth (smoothD hf _) 0).comp (hp.prodMk contDiff_id)

theorem chordSlope_eq {p : V → V} (hf : ContDiff ℝ ∞ f) (he : p x = x) :
    chordSlope a f p x = D a f x := by
  simpa only [chordSlope,he,sub_self,map_zero,zero_add,Nat.cast_zero,one_mul] using
    chord_law (smoothD hf a) 0 x x

theorem filled_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ y, g y = 0 → f y = 0)
    (hs : ∀ y, g y = 0 → D a g y ≠ 0)
    (hp : ∀ x, g x = 0 → ∃ p : V → V, ContDiff ℝ ∞ p ∧ p x = x ∧
      ∀ y, g (p y) = 0 ∧ ∃ t : ℝ, y - p y = t • a) :
    ContDiff ℝ ∞ (filled a f g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : g x = 0
  · obtain ⟨p,hp,he,hm⟩ := hp _ hx
    have hn : chordSlope a g p x ≠ 0 := by rw [chordSlope_eq hg he]; exact hs _ hx
    have hd := (chordSlope_smooth (a := a) hg hp)
    apply ((chordSlope_smooth (a := a) hf hp).contDiffAt.div hd.contDiffAt hn).congr_of_eventuallyEq
    filter_upwards [hd.continuous.continuousAt.eventually_ne hn] with y hy
    obtain ⟨hz,t,ht⟩ := hm y
    have hf' : t * chordSlope a f p y = f y := (chord_gradient hf ht).trans
      (by rw [h _ hz,sub_zero])
    have hg' : t * chordSlope a g p y = g y := (chord_gradient hg ht).trans
      (by rw [hz,sub_zero])
    by_cases h₀ : t = 0
    · have he' : p y = y := (sub_eq_zero.mp (by simpa [h₀] using ht)).symm
      rw [he'] at hz
      simp only [Pi.div_apply,filled,hz,if_true,chordSlope_eq hf he',chordSlope_eq hg he']
    have hy' : g y ≠ 0 := hg' ▸ mul_ne_zero h₀ hy
    rw [filled,if_neg hy',Pi.div_apply,← hf',← hg',mul_div_mul_left _ _ h₀]
  apply (hf.contDiffAt.div hg.contDiffAt hx).congr_of_eventuallyEq
  filter_upwards [hg.continuous.continuousAt.eventually_ne hx] with y hy
  rw [filled,if_neg hy,Pi.div_apply]
end
end PolarHeat.Harmonic
