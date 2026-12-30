/-
Evaluate the gauge on the stratum and unscale the initial integral.
-/
import PolarHeat.RegularProduct
import PolarHeat.InitialExpansion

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

variable {ε r : ℝ} (A : ProductGerm R q)

omit [FiniteDimensional ℝ V] in
lemma Line.log_add (e : Line R q d) :
    ∀ᶠ s : ℝ in 𝓝 0, logWall R q (s • d) + logAmp R (q+s • d) = logProduct R q (q+s • d) := by
  have hn (i : ι) : ∀ᶠ s : ℝ in 𝓝 0,
      ⟪(R i).a,q⟫ ≠ 0 → ¬inc (q+s • d) (R i).a ∨
      (|⟪(R i).a,q⟫| = 1 ∧ ⟪(R i).a,s • d⟫ = 0) := by
    by_cases hi : inc q (R i).a
    · exact Eventually.of_forall fun s hv => .inr ⟨((inc_cases e i).mp hi).resolve_left hv,
        by rw [real_inner_smul_right,e.tangent i hi,mul_zero]⟩
    exact ((show Continuous (fun s : ℝ => sin (π * ⟪(R i).a,q+s • d⟫)) by fun_prop).continuousAt.eventually_ne
      (x := 0) (y := 0) (by simpa using hi)).mono fun _ hv _ => .inl hv
  filter_upwards [eventually_all.mpr hn] with s hs
  rw [log_identity e hs,sub_eq_self]
  exact sum_eq_zero fun i hi => by
    rw [real_inner_smul_right,e.tangent i (inc_wall (mem_walls.mp hi)),mul_zero,log_zero,mul_zero]

open Metric
variable [MeasurableSpace V] [BorelSpace V]

namespace LocalData
variable (m : LocalData R G q d)

theorem initial_eq : ∀ᶠ s : ℝ in 𝓝 0, ∀ t : ℝ,
    m.initial t s = mass R q (incident R q) * A.val (q+s • d) *
      (scaledFace R G q d t s / amp R (q+s • d)) := by
  have hd : Tendsto (fun s : ℝ => s • d) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => s • d) by fun_prop).tendsto 0
  have hq := hd.const_add q
  rw [add_zero] at hq
  filter_upwards [hd.eventually m.cut.near,hd.eventually m.a.germ,hq.eventually A.germ,
    m.line.log_add] with s hχ hh ha he t
  simp only [initial,start,P,Gauge.U,scaledFace,amp,hχ,hh,ha,← he,exp_add]
  have hp := exp_pos (logAmp R (q+s • d))
  field_simp
end LocalData
end
end PolarHeat.Stratum
