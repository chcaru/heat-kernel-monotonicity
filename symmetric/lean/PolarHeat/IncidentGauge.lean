/-
An equivariant positive gauge and the resulting smooth potential across all walls.
-/
import PolarHeat.IncidentDensity
import PolarHeat.ExtendSmooth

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

open Metric

abbrev liftV (f : V → ℝ) : ℝ × V → ℝ := fun p => f p.2

structure Gauge (R : ι → Factor V) (q : V) where
  h : V → ℝ
  pos : ∀ x, 0 < h x
  reg : ContDiff ℝ ∞ h
  fixed : ∀ i, inc q (R i).a → ∀ x, h (bounce (R i).a x) = h x
  germ : h =ᶠ[𝓝 0] fun x => exp (logWall R q x)

theorem Gauge.exists_gauge (c : CentralForm R L) (w : Weyl R) (q : V) :
    Nonempty (Gauge R q) := by
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (logWall_near R q)
  let b : ContDiffBump (0:ℝ) := ⟨δ^2/2,δ^2,by positivity,half_lt_self (by positivity)⟩
  have hb : ContDiff ℝ ∞ (fun z : V => b (‖z‖^2)) := b.contDiff.comp (contDiff_norm_sq ℝ)
  refine ⟨⟨fun z => exp (b (‖z‖^2) * logWall R q z), fun _ => exp_pos _,
    ContDiff.exp (contDiff_iff_contDiffAt.mpr fun z => ?_),?_,?_⟩⟩
  · by_cases hz : z ∈ closedBall (0:V) δ
    · exact hb.contDiffAt.mul (hs hz)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
    have hh : δ < dist y 0 := lt_of_not_ge hy
    rw [dist_zero_right] at hh
    have ho : b.rOut ≤ dist (‖y‖^2) 0 := by
      rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_lt_sq₀ hδ.le (norm_nonneg _)).mpr hh |>.le
    rw [b.zero_of_le_dist ho,zero_mul]
  · intro i hi x
    rw [(bounce _).norm_map,logWall_move c (bounce_period c hi) (c.permutes (w i))]
  have ht : Tendsto (fun x : V => ‖x‖^2) (𝓝 0) (𝓝 0) := by
    simpa using! (contDiff_norm_sq ℝ (E := V) (n := 1)).continuous.tendsto 0
  filter_upwards [ht.eventually b.eventuallyEq_one] with x hx
  rw [show b (‖x‖^2) = 1 from hx,one_mul]

theorem Gauge.sym (g : Gauge R q) : Sym R q (liftV g.h) :=
  ⟨g.reg.comp contDiff_snd,fun i hi _ => g.fixed i hi⟩

variable [FiniteDimensional ℝ V]

def Gauge.potential (g : Gauge R q) (x : V) :=
  -model R q (liftV g.h) (0,x) / g.h x

lemma Gauge.stable (g : Gauge R q) (c : CentralForm R L) (w : Weyl R) :
    Sym R q (liftV g.potential) := by
  have hm := g.sym.model_sym c w
  refine ⟨?_,fun i hi s x => ?_⟩
  · exact (hm.smooth.comp (contDiff_const.prodMk contDiff_snd)).neg.div
      (g.reg.comp contDiff_snd) (fun p => (g.pos _).ne')
  simp only [liftV,potential,hm.fixed i hi,g.fixed i hi]

lemma Gauge.potential_free (g : Gauge R q) (hx : Free R q x) :
    g.potential x = -rationalOp R q g.h x / g.h x := by
  rw [potential,g.sym.eq hx]
  rfl
end
end PolarHeat.Stratum
