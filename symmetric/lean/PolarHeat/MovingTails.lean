/-
Remainders with a joint limit for the value and tangential derivative, closed under addition and multiplication.
-/
import PolarHeat.FaceMultiplication
import PolarHeat.OffPulseDecay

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

structure Tail (A : ℝ → ℝ × V → ℝ) : Prop where
  reg : ∀ t, 0 < t → ContDiff ℝ 1 (A t)
  value : ∃ a, Tendsto (Function.uncurry A) (atStart 0) (𝓝 a)
  slope : ∃ b, Tendsto (fun p => D clock (A p.1) p.2) (atStart 0) (𝓝 b)

namespace Tail

theorem smooth (h : ContDiff ℝ ∞ (Function.uncurry A)) : Tail A := by
  refine ⟨fun t _ => (h.comp (contDiff_const.prodMk contDiff_id)).of_le (by decide),
    ⟨_, (h.continuous.tendsto _).comp atStart_zero⟩,?_⟩
  let v : ℝ × ℝ × V := (0,clock)
  have hd : Continuous (D v (Function.uncurry A)) := (smoothD h v).continuous
  refine ⟨_, ((hd.tendsto _).comp atStart_zero).congr' (Eventually.of_forall ?_)⟩
  rintro ⟨t,z⟩
  have he := ((h.differentiable (by simp) (t,z)).hasFDerivAt.comp z
    ((hasFDerivAt_const t z (𝕜 := ℝ)).prodMk (hasFDerivAt_id z)))
  have hr : fderiv ℝ (A t) z = _ := he.fderiv
  change D v (Function.uncurry A) (t,z) = fderiv ℝ (A t) z clock
  rw [hr]
  rfl

theorem add (h : Tail A) (k : Tail B) : Tail (fun t z => A t z + B t z) := by
  obtain ⟨ha,⟨a,hv⟩,⟨a',hw⟩⟩ := h
  obtain ⟨hb,⟨b,hx⟩,⟨b',hy⟩⟩ := k
  refine ⟨fun t ht => (ha t ht).add (hb t ht),⟨_,hv.add hx⟩,⟨_,(hw.add hy).congr' ?_⟩⟩
  filter_upwards [atStart_pos] with p hp
  dsimp only [D]
  rw [fderiv_fun_add ((ha _ hp).differentiable one_ne_zero _)
    ((hb _ hp).differentiable one_ne_zero _)]
  rfl

theorem mul (h : Tail A) (k : Tail B) : Tail (fun t z => A t z * B t z) := by
  obtain ⟨ha,⟨a,hv⟩,⟨a',hw⟩⟩ := h
  obtain ⟨hb,⟨b,hx⟩,⟨b',hy⟩⟩ := k
  refine ⟨fun t ht => (ha t ht).mul (hb t ht),⟨_,hv.mul hx⟩,
    ⟨_,((hw.mul hx).add (hv.mul hy)).congr' ?_⟩⟩
  filter_upwards [atStart_pos] with p hp
  dsimp only [D,Function.uncurry]
  rw [fderiv_fun_mul ((ha _ hp).differentiable one_ne_zero _)
    ((hb _ hp).differentiable one_ne_zero _)]
  simp only [add_apply,_root_.smul_apply,smul_eq_mul]
  ring
end Tail
end
end PolarHeat.Stratum
