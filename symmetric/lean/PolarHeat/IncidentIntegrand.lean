/-
The complete integrand, including the moving Gaussian and both transport terms, is invariant under the incident group.
-/
import PolarHeat.IncidentHeat
import PolarHeat.WeightedEvolution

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

open Harmonic
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}
    {A T : V ≃ₗᵢ[ℝ] V} {u w z : V} {s : ℝ}

omit [FiniteDimensional ℝ V] in
lemma Y_fixed (e : Line R q d) (t s : ℝ) (T : stabilizer R q) (x : V) :
    Y R q d t s (T.val x) = Y R q d t s x := by
  refine fixed_iff.mpr ?_ T x
  intro i hi y
  have hb : bounce (R i).a (y-s • d) = bounce (R i).a y - s • d := by
    rw [map_sub,map_smul,bounce_fixed (e.tangent _ hi)]
  simp only [Y,pulse,← hb,heatPhase_eq,LinearIsometryEquiv.norm_map]

theorem LocalData.integrand_fixed (m : LocalData R G q d) (h : AffineHeat R G q)
    (s u : ℝ) (ht : u < t) :
    ∀ T : stabilizer R q, ∀ x, m.integrand t s u (T.val x) = m.integrand t s u x := by
  obtain ⟨h₁,h₂,-⟩ := m.a.transport m.flow.central m.flow.weyl m.line
  intro T x
  have ha := (fixed_iff (R := R) (q := q) (f := fun y => m.a.one d (s,y))).mpr
    (fun i hi => h₁.fixed i hi s) T x
  have hb := (fixed_iff (R := R) (q := q) (f := fun y => m.a.two d (s,y))).mpr
    (fun i hi => h₂.fixed i hi s) T x
  have hh := (fixed_iff (R := R) (q := q) (f := fun y => G (t-u) (q+y))).mpr
    (h (t-u) (sub_pos.mpr ht)) T x
  rw [integrand,test,Gauge.kernel,Y_fixed m.line,Gauge.B,ha,hb,m.fixed,
    Gauge.U,fixed_iff.mpr m.a.fixed T x,hh]
  rfl

end
end PolarHeat.Stratum
