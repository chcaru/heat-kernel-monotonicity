/-
A product rule retaining the explicit smooth coefficients of a local first-order expansion.
-/
import PolarHeat.MovingTails

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable {A B T : ℝ → ℝ × V → ℝ} {H' F' : ℝ × V → ℝ}

structure Series (A : ℝ → ℝ × V → ℝ) (F H : ℝ × V → ℝ) : Prop where
  leading : ContDiff ℝ ∞ F
  linear : ContDiff ℝ ∞ H
  expansion : ∃ T : ℝ → ℝ × V → ℝ, Tail T ∧ ∀ᶠ p in atStart (0 : ℝ × V),
    A p.1 p.2 = F p.2 + p.1 * H p.2 + p.1^2 * T p.1 p.2

namespace Series

theorem poly (hf : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ H) (ht : ContDiff ℝ ∞ H') :
    Series (fun t z => F z + t * H z + t^2 * H' z) F H :=
  ⟨hf,hh,fun _ => H',Tail.smooth (ht.comp contDiff_snd),Eventually.of_forall fun _ => rfl⟩

theorem fixed (hf : ContDiff ℝ ∞ F) :
    Series (fun _ => F) F (fun _ => 0) := by
  simpa using! poly hf (contDiff_const (c := (0:ℝ))) (contDiff_const (c := (0:ℝ)))

theorem mul (h : Series A F H) (k : Series B F' H') :
    Series (fun t z => A t z * B t z) (fun z => F z * F' z)
      (fun z => F z * H' z + H z * F' z) := by
  obtain ⟨hf,hh,T,ht,ha⟩ := h
  obtain ⟨hf',hh',U,hu,hb⟩ := k
  have hv : Tail (fun t z => F z + t * H z) :=
    Tail.smooth ((hf.comp contDiff_snd).add (contDiff_fst.mul (hh.comp contDiff_snd)))
  have hw : Tail (fun t z => F' z + t * H' z) :=
    Tail.smooth ((hf'.comp contDiff_snd).add (contDiff_fst.mul (hh'.comp contDiff_snd)))
  have h₀ : Tail (fun _ z => H z * H' z) :=
    Tail.smooth ((hh.mul hh').comp contDiff_snd)
  have h₂ : Tail (fun t (_ : ℝ × V) => t^2) := Tail.smooth (contDiff_fst.pow 2)
  refine ⟨hf.mul hf',(hf.mul hh').add (hh.mul hf'),_,
    (h₀.add (hv.mul hu)).add (ht.mul (hw.add (h₂.mul hu))),?_⟩
  filter_upwards [ha,hb] with p h₁ h₂
  rw [h₁,h₂]
  ring

theorem congr (h : Series A F H)
    (ha : ∀ᶠ p in atStart (0:ℝ × V), B p.1 p.2 = A p.1 p.2) :
    Series B F H := by
  obtain ⟨hf,hh,T,ht,he⟩ := h
  exact ⟨hf,hh,T,ht,(ha.and he).mono fun _ hz => hz.1.trans hz.2⟩

end Series
end
end PolarHeat.Stratum
