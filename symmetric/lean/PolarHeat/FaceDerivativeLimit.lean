/-
Take the limit using uniqueness of the face coefficient, without a bound on the interior derivative.
-/
import PolarHeat.DifferentiateFace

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

open Metric
variable [MeasurableSpace V] [BorelSpace V]

variable {ε r : ℝ} (A : ProductGerm R q) (B : WallGerm R q ε)
attribute [local instance] formNorm formSpace

namespace LocalData
variable (m : LocalData R G q d)

lemma coefficients : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < 1 ∧
    ∃ (B : WallGerm R q ε) (k : ℝ), m.HasCoefficient A k (m.coefficient A B) ∧
      deriv (m.coefficient A B) 0 =
      (1-ε) * deriv (innerCoeff R G q d ε) 0 + ε * m.velocity ε +
        ε/(1-ε) * deriv (A.ratio d) 0 - shift R q d := by
  filter_upwards [m.initial_expansion,m.small_center,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with ε hx hk he hl
  have he' : 0 < ε := he
  have hl' : ε < 1 := hl
  obtain ⟨j⟩ := m.flow.interior _ (m.line.interior (sub_pos.mpr hl') (sub_lt_self _ he'))
  obtain ⟨B⟩ := wall_germ R q he'
  exact ⟨hl',B,_,m.normalize A B j he' hl' hk.2 (hx j),m.coefficient_deriv A B j⟩

lemma contraction_limit {p : ℝ → ℝ} {u : ℝ → ℝ} {b w r : ℝ}
    (hu : Continuous u)
    (hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < 1 ∧
      b = (1-ε)*p ε + ε*u ε + ε/(1-ε)*r - w) :
    Tendsto (fun ε => p ε - w) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  let f := fun ε => (b+w-ε*u ε-ε/(1-ε)*r)/(1-ε)-w
  have hc : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 b) := by
    simpa [f] using! hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  refine ht.congr' ?_
  filter_upwards [hp] with ε he
  have ha := (sub_pos.mpr he.1).ne'
  unfold f
  rw [he.2]
  field_simp
  ring

theorem HasCoefficient.derivative {m : LocalData R G q d} {A : ProductGerm R q}
    {b : ℝ → ℝ} {k : ℝ} (h : m.HasCoefficient A k b) :
    Tendsto (fun ε => deriv (innerCoeff R G q d ε) 0 - shift R q d)
       (𝓝[>] (0:ℝ)) (𝓝 (deriv b 0)) := by
  apply contraction_limit (r := deriv (A.ratio d) 0) m.velocity_cont
  filter_upwards [m.coefficients A] with ε he
  obtain ⟨hl,B,k',h',hd⟩ := he
  exact ⟨hl,(h.unique h').trans hd⟩
end LocalData
end
end PolarHeat.Stratum
