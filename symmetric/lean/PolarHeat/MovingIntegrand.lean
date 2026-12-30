/-
Split the time derivative of the integrand into the explicit defect and a Green term.
-/
import PolarHeat.LocalizedDefect
import PolarHeat.LocalParameterRule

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

omit [FiniteDimensional ℝ V] in
lemma pulse_joint (b : ℝ) (hu : 0 < u) (x : V) :
    ContDiffAt ℝ ∞ (Function.uncurry (pulse b)) (u,x) := by
  have ht : ContDiffAt ℝ ∞ (@Prod.fst ℝ V) (u,x) := contDiffAt_fst
  exact (ht.rpow contDiffAt_const hu.ne').mul
    (((contDiffAt_const.div ht hu.ne').mul (heatPhase_smooth.contDiffAt.comp _
      contDiffAt_snd)).exp)

namespace LocalData
variable (m : LocalData R G q d)

def integrand (t s u : ℝ) (x : V) := m.test u s x * m.a.U G (t-u) x

def noise (t u s : ℝ) (x : V) :=
  Y R q d u s x * m.err u s x * m.a.U G (t-u) x

lemma joint (hu : 0 < u) (ht : u < t) (s : ℝ) (x : V) :
    ContDiffAt ℝ ∞ (Function.uncurry (m.integrand t s)) (u,x) := by
  have hh : ContDiffAt ℝ ∞ (fun p : ℝ × V => Y R q d p.1 s p.2) (u,x) :=
    (pulse_joint _ hu (x-s • d)).comp (u,x)
      (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
  have hk : ContDiffAt ℝ ∞ (fun p : ℝ × V => m.a.B d p.1 s p.2) (u,x) :=
    m.poly.contDiffAt.comp _ (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  exact ((hh.mul hk).mul (m.cut.smooth.contDiffAt.comp _ contDiffAt_snd)).mul
    ((m.a.smooth m.flow (sub_pos.mpr ht) x).comp (u,x)
      ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd))

lemma off (t s u : ℝ) (hx : x ∉ tsupport m.χ) : m.integrand t s u x = 0 := by
  simp [integrand,test,image_eq_zero_of_notMem_tsupport hx]

lemma split_time (hu : 0 < u) (ht : u < t) (s : ℝ) (hx : Free R q x) :
    m.noise t u s x = part (m.integrand t s) u x + (m.test u s x *
      rationalOp R q (m.a.U G (t-u)) x - m.a.U G (t-u) x * rationalOp R q (m.test u s) x) := by
  by_cases hχ : x ∈ tsupport m.χ
  · have hd := (m.equation x hχ hx (t-u) (sub_pos.mpr ht)).comp u
      ((hasDerivAt_id' u).const_sub t)
    rw [part]
    have hh := (m.test_time hx hu s).fun_mul hd
    simp only [Function.comp_def] at hh
    unfold integrand noise
    rw [hh.deriv]
    ring
  have he : m.test u s =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hχ] with y hy
    rw [test,show m.χ y = 0 from hy,mul_zero]
  have hk : rationalOp R q (m.test u s) x = 0 := by
    unfold rationalOp euclidean second
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq,he.fderiv_eq]
    simp
  simp [part,noise,m.err_out hχ,hk,show m.test u s x = 0 from he.eq_of_nhds,
    show (fun r => m.integrand t s r x) = (fun _ => 0) from funext fun _ => m.off _ _ _ hχ]
end LocalData
end
end PolarHeat.Stratum
