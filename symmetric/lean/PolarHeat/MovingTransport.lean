/-
Smooth transport equations along chords with moving central endpoint.
-/
import PolarHeat.ConjugateHeat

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

def ride (n : ℕ) (d : V) (F : ℝ × V → ℝ) (p : ℝ × V) :=
  chord n (slice F p.1) (p.1 • d) p.2

lemma ride_joint (n : ℕ) (d : V) (F : ℝ × V → ℝ) (p : ℝ × V) :
    ride n d F p = chord n F (p.1,p.1 • d) p := by
  apply intervalIntegral.integral_congr
  intro r _
  rcases p with ⟨a,b⟩
  simp only [Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,slice]

lemma ride_law (h : ContDiff ℝ ∞ F) (n : ℕ) (d : V) (s : ℝ) (x : V) :
    fderiv ℝ (slice (ride n d F) s) x (x-s • d) +
      ((n:ℝ)+1) * ride n d F (s,x) = F (s,x) :=
  chord_law (slice_smooth h s) n (s • d) x

lemma ride_smooth (h : ContDiff ℝ ∞ F) (n : ℕ) (d : V) :
    ContDiff ℝ ∞ (ride n d F) := by
  rw [funext (ride_joint n d F)]
  exact (chord_smooth h n).comp
    ((contDiff_fst.prodMk (contDiff_fst.smul contDiff_const)).prodMk contDiff_id)

omit [Fintype ι] in
lemma Sym.ride (h : Sym R q F) (e : Line R q d) (n : ℕ) :
    Sym R q (ride n d F) := by
  refine ⟨ride_smooth h.smooth n d,fun i hi s x => ?_⟩
  have hm := chord_move (f := slice F s) (bounce (R i).a) (h.fixed i hi s) n (s • d) x
  rw [map_smul,bounce_fixed (e.tangent i hi)] at hm
  exact hm

variable [FiniteDimensional ℝ V]

namespace Gauge
variable (a : Gauge R q)

def op (F : ℝ × V → ℝ) (p : ℝ × V) := model R q F p + a.potential p.2 * F p

lemma op_sym (h : Sym R q F) (c : CentralForm R L) (w : Weyl R) :
    Sym R q (a.op F) := by
  have hm := h.model_sym c w
  have hv := a.stable c w
  refine ⟨hm.smooth.add (hv.smooth.mul h.smooth), fun i hi s x => ?_⟩
  rw [op,op,hm.fixed i hi,h.fixed i hi,
    show a.potential (bounce (R i).a x) = a.potential x from hv.fixed i hi s x]

def one (d : V) := ride 0 d (liftV a.potential)
def two (d : V) := ride 1 d (a.op (a.one d))
def rest (d : V) := a.op (a.two d)

theorem transport (c : CentralForm R L) (w : Weyl R) (e : Line R q d) :
    Sym R q (a.one d) ∧ Sym R q (a.two d) ∧ Sym R q (a.rest d) := by
  have h := (a.stable c w).ride e 0
  have k := (a.op_sym h c w).ride e 1
  exact ⟨h,k,a.op_sym k c w⟩

end Gauge
end
end PolarHeat.Stratum
