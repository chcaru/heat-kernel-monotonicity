/-
The two transport identities hold at the incident walls and at their intersections.
-/
import PolarHeat.IncidentExtension
import PolarHeat.FaceDefect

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

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

omit [Fintype ι] [FiniteDimensional ℝ V] in
lemma Sym.frozen (h : Sym R q F) (s : ℝ) :
    Sym R q (liftV (slice F s)) :=
  ⟨(slice_smooth h.smooth s).comp contDiff_snd, fun i hi _ => h.fixed i hi s⟩

theorem Sym.evaluate (h : Sym R q F) (c : CentralForm R L) (s : ℝ) (x : V) :
    model R q F (s,x) = L₀ R q (slice F s) x := by
  apply tendsto_nhds_unique_of_frequently_eq (f := slice (model R q F) s) (l := 𝓝 x)
    (slice_smooth (model_smooth h.smooth R q) s).continuous.continuousAt
    (h.frozen s).extension.continuous.continuousAt
  exact (free_often c x q).mono fun y hy => (h.eq hy s).trans ((h.frozen s).op_free hy).symm

theorem Gauge.transport_all (a : Gauge R q) (c : CentralForm R L) (w : Weyl R)
    (e : Line R q d) (s : ℝ) (x : V) :
    fderiv ℝ (slice (a.one d) s) x (x-s • d) + a.one d (s,x) = a.potential x ∧
    fderiv ℝ (slice (a.two d) s) x (x-s • d) + 2*a.two d (s,x) =
      L₀ R q (slice (a.one d) s) x + a.potential x * a.one d (s,x) ∧
    a.rest d (s,x) = L₀ R q (slice (a.two d) s) x + a.potential x * a.two d (s,x) := by
  obtain ⟨h,k,_⟩ := a.transport c w e
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.cast_zero,zero_add,one_mul] using!
      ride_law (a.stable c w).smooth 0 d s x
  · have he := ride_law (a.op_sym h c w).smooth 1 d s x
    rw [Nat.cast_one,one_add_one_eq_two,op,h.evaluate c] at he
    exact he
  · rw [rest,op,k.evaluate c]

end
end PolarHeat.Stratum
