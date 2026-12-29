/-
Convert the four elementary equations to a triangular system for weighted means.
-/
import PolarHeat.EvenModes

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable [FiniteDimensional ℝ V] {a b c x y : V} {F G : V → ℝ}
    {u v w t i j k l r m s : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {f : Fin 3 → V} {L : Submodule ℤ V} {e M : ℝ}
    {T : (V → ℝ) →ₗ[ℝ] ℝ}

variable (h : Setting r m s a b c R L) (p : Moments L R e G T M)
include h p


omit h in
lemma integrate_eq (hf : Periodic L F) (hs : ContDiff ℝ ∞ F)
    {g : V → ℝ} (hg : Continuous g) {k : ℝ} (hk : k ≠ 0)
    (ha : ∀ x, Free R x → radialOp R F x = k*g x) : T g = 0 := by
  have hz := p.equation F (k • g) hf hs (continuous_const.smul hg) ha
  rw [map_smul,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hk

omit p [FiniteDimensional ℝ V] in
lemma nonzero : -(π^2/r) ≠ 0 := by have := h.pos;exact neg_ne_zero.mpr (by positivity)

lemma vector_mean :
    (4+2*s+8*m)*T (vector a b c) + 6*s*T 1 = 0 := by
  have ha := integrate_eq p h.pv (h.vector_jet 0).smooth
    (g := (4+2*s+8*m) • vector a b c + (6*s) • (1 : V → ℝ))
    (by have hc0 := (h.vector_jet 0).smooth.continuous; fun_prop) (nonzero h)
    (fun x hx => by simpa using h.vector_op hx)
  simpa only [map_add,map_smul,smul_eq_mul] using ha

lemma minor_mean :
    (8+4*s+12*m)*T (minor a b c) + 4*s*T (vector a b c) + 12*m*T 1 = 0 := by
  have ha := integrate_eq p h.pq (h.minor_jet 0).smooth
    (g := (8+4*s+12*m) • minor a b c + (4*s) • vector a b c + (12*m) • (1 : V → ℝ))
    (by have hc0 := (h.vector_jet 0).smooth.continuous; have hc1 := (h.minor_jet 0).smooth.continuous; fun_prop) (nonzero h)
    (fun x hx => by simpa using h.minor_op hx)
  simpa only [map_add,map_smul,smul_eq_mul] using ha

lemma triple_mean :
    (12+6*s+12*m)*T (triple a b c)+2*s*T (minor a b c)+4*m*T (vector a b c) = 0 := by
  have ha := integrate_eq p h.pt (h.triple_jet 0).smooth
    (g := (12+6*s+12*m) • triple a b c+(2*s) • minor a b c+(4*m) • vector a b c)
    (by have hc0 := (h.vector_jet 0).smooth.continuous; have hc1 := (h.minor_jet 0).smooth.continuous; have hc2 := (h.triple_jet 0).smooth.continuous; fun_prop) (nonzero h)
    (fun x hx => by simpa using h.triple_op hx)
  simpa only [map_add,map_smul,smul_eq_mul] using ha

lemma product_mean :
    (3+3*s+6*m)*T (product a b c) = 0 := by
  have ha := integrate_eq p h.pp (h.product_jet 0).smooth
    (g := (3+3*s+6*m) • product a b c)
    (by have hc0 := (h.product_jet 0).smooth.continuous; fun_prop) (nonzero h)
    (fun x hx => by simpa using h.product_op hx)
  simpa only [map_add,map_smul,smul_eq_mul] using ha


lemma square_mean :
    (16+4*s+16*m)*T (vector a b c * vector a b c) +
      12*s*T (vector a b c)-24*T 1-16*T (minor a b c) = 0 := by
  have ha := (h.vector_jet 0).smooth
  have hb := (h.minor_jet 0).smooth
  have hp : Periodic L (vector a b c * vector a b c) :=
    fun x z hz => by simp only [Pi.mul_apply,h.pv x z hz]
  have hh := integrate_eq p hp (ha.mul ha)
    (g := (16+4*s+16*m) • (vector a b c * vector a b c) +
      (12*s) • vector a b c - (24:ℝ) • (1 : V → ℝ) - (16:ℝ) • minor a b c)
    (by have := ha.continuous; have := hb.continuous;fun_prop) (nonzero h)
    (fun x hx => by simpa using! h.square_op hx)
  simpa only [map_sub,map_add,map_smul,smul_eq_mul] using hh

lemma mixed_mean :
    (11+5*s+14*m)*T (vector a b c * product a b c) +
      (6*s-12)*T (product a b c) = 0 := by
  have ha := (h.vector_jet 0).smooth
  have hb := (h.product_jet 0).smooth
  have hp : Periodic L (vector a b c * product a b c) :=
    fun x z hz => by simp only [Pi.mul_apply,h.pv x z hz,h.pp x z hz]
  have hh := integrate_eq p hp (ha.mul hb)
    (g := (11+5*s+14*m) • (vector a b c * product a b c) + (6*s-12) • product a b c)
    (by have := ha.continuous; have := hb.continuous;fun_prop) (nonzero h)
    (fun x hx => by simpa using! h.mixed_op hx)
  simpa only [map_add,map_smul,smul_eq_mul] using hh
end
end PolarHeat.ClassicalType.Band
