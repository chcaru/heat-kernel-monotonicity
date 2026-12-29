/-
Coordinate Laplacian and squared gradient with the common metric factor r kept explicit.
-/
import PolarHeat.TripleGeneric
import PolarHeat.TransportFunction

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff


variable (h : Data (n := 2) r 2 0 1 f R L)
include h

lemma Data.short_length (i : Fin 3) : ‖rescale r (f i)‖^2 = 1/r := by
  rw [rescale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,h.size,inv_pow]
  have hr := h.positive
  field_simp

lemma Data.long_length (i j : Fin 3) (he : i ≠ j) :
    ‖rescale r (f i)-rescale r (f j)‖^2 = 2/r ∧
    ‖rescale r (f i)+rescale r (f j)‖^2 = 2/r := by
  have ho : ⟪rescale r (f i),rescale r (f j)⟫ = 0 := by
    rw [rescale,rescale,real_inner_smul_left,real_inner_smul_right,h.hf.ortho i j he]
    ring
  rw [norm_sub_sq_real,norm_add_sq_real,h.short_length,h.short_length,ho]
  constructor <;> ring

lemma Data.triple_trace {p : ℝ → ℝ} {C : ℝ} (hp : Law p C) (x : V) :
    traceTerm R p C x =
      Triple.trace (derivative p C) (entry r f x 0) (entry r f x 1) (entry r f x 2) / r := by
  let u (a : V) := derivative p C ⟪a,x⟫ * ‖a‖^2
  have hv : Function.Even u := by
    intro a
    simp only [u,derivative,inner_neg_left,hp.odd,neg_sq,norm_neg]
  have he : traceTerm R p C x = mass R u / 2 := by
    rw [traceTerm,mass,sum_div]
    exact sum_congr rfl fun _ _ => by unfold u;ring
  obtain ⟨ha,hb⟩ := h.long_length 0 1 (by decide)
  obtain ⟨hc,hd⟩ := h.long_length 0 2 (by decide)
  obtain ⟨he',hf⟩ := h.long_length 1 2 (by decide)
  rw [he,h.three_mass _ hv]
  simp only [u,pair,inner_sub_left,inner_add_left,h.short_length,ha,hb,hc,hd,he',hf,
    entry,Triple.trace,longs]
  ring

lemma Data.triple_norm (x : V) : ‖x‖^2 =
    (⟪x,f 0⟫^2+⟪x,f 1⟫^2+⟪x,f 2⟫^2) / r := by
  rw [h.toChart.squares x]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,entry,
    rescale,real_inner_comm x,real_inner_smul_right]
  have hr := h.positive
  field_simp
  ring_nf
  rfl

lemma Data.pot_formula {p : ℝ → ℝ} {C : ℝ} (hp : Law p C) (x : V) :
    pot R p C x = potential p C (entry r f x 0) (entry r f x 1) (entry r f x 2) / r := by
  rw [pot,h.triple_trace hp,h.triple_norm,h.triple_vector hp,h.triple_vector hp,
    h.triple_vector hp,← add_div]
  rfl

lemma Data.transport_ratio [FiniteDimensional ℝ V] (hs : Simple R) (hx : Inside r f x) :
    radialOp R (amp R) x / amp R x =
      (14*π^2 - longs (fun y => g y + y*gp y)
        (entry r f x 0) (entry r f x 1) (entry r f x 2) / 2)/r := by
  rw [(h.generic hs hx).ratio,h.pot_formula rational_law,h.pot_formula trigonometric_law,
    rational_law.ident hx,trigonometric_law.ident hx]
  simp only [longs]
  rw [g_primitive hx.d,g_primitive hx.e,g_primitive hx.f,
    g_primitive hx.g,g_primitive hx.h,g_primitive hx.i]
  ring
end
end PolarHeat.ClassicalType
