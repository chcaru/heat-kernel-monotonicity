/-
Exact removal of the exponential and power normalization on the original line.
-/
import PolarHeat.SmoothStratum

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

def remainder (R : ι → Factor V) (G : ℝ → V → ℝ) (q d : V) (c : ℝ) (b : ℝ → ℝ) :=
  errorTerm (fun t s => scaledFace R G q d t s / (c * amp R (q+s • d))) b

lemma unscale (R : ι → Factor V) (G : ℝ → V → ℝ) (q d : V) {c : ℝ}
    (hc : 0 < c) (b : ℝ → ℝ) (ht : 0 < t) (s : ℝ) :
    G t (q+s • d) = c * pulse (order R q) t (q+s • d) * amp R (q+s • d) *
      (1 + t*b s + remainder R G q d c b t s) := by
  have hp : 0 < amp R (q+s • d) := exp_pos _
  have hw := reversePulse_mul (order R q) ht (q+s • d)
  rw [remainder,errorTerm,scaledFace]
  symm
  calc
    _ = G t (q+s • d) * (pulse (order R q) t (q+s • d) *
        reversePulse (order R q) t (q+s • d)) := by
      field_simp
      ring
    _ = _ := by rw [hw,mul_one]

lemma pulse_display (a t : ℝ) (x : V) :
    pulse a t x = t^(-a) * exp (-‖x‖^2/(4*t)) := by
  rw [pulse,heatPhase_eq]
  congr 2
  ring

end
end PolarHeat.Stratum
