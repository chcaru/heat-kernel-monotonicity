/-
Cancel the positive normalization constant and polar factors at a fixed contraction.
-/
import PolarHeat.PrincipalContraction
import PolarHeat.FaceCoefficient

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

variable {ε : ℝ}
attribute [local instance] formNorm formSpace
namespace LocalData
variable (m : LocalData R G q d) (j : InteriorAt R ((1-ε) • q) G)

lemma balance {C μ P A b δ L T : ℝ} (hc : 0 < C) (hm : 0 < μ) (hp : 0 < P)
    (ht : T = 2 * μ * A)
    (he : C * (δ/2 * T + μ * (P*L)) = C * (μ * P) * b) :
    b = L + δ*A/P := by
  rw [mul_assoc C (μ * P)] at he
  have h₀ := (mul_left_cancel₀ hc.ne' he)
  rw [ht] at h₀
  apply mul_left_cancel₀ (mul_pos hm hp).ne'
  rw [← h₀]
  field_simp
  ring

include j in
theorem first_balance (A : ProductGerm R q) (B : WallGerm R q ε)
    (he : 0 < ε) (hl : ε < 1) (hk : m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z)) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      m.coefficient A B s = (1-ε) * innerCoeff R G q d ε s + ε * m.motion (ε,s) +
        ε*(1-ε)*traceBF R q ((1-ε) • (q+s • d)) / BF R q ((1-ε) • (q+s • d)) := by
  have ht : Tendsto (fun s : ℝ => (s,(0:V))) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [m.trace_principal j he hl hk,ht.eventually (m.linear_eq j),
    ht.eventually (m.BF_principal j he hl hk),m.first_eq A B j he hl hk,
    m.principal_axis A B j he hl hk,principal_positive R q d he hl] with s hT hL hP hF hA hp
  refine balance (constant_pos j he hl) (μ0_pos m.flow q) hp hT ?_
  rw [first,leading,hL,mul_assoc _ (μ0 R q * _) (A.val _),mul_assoc (μ0 R q) _ (A.val _),← hA,hP] at hF
  simpa only [spot,add_zero,innerCoeff,travel,center,motion] using hF

end LocalData

end
end PolarHeat.Stratum
