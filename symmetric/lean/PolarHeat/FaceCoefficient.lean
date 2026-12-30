/-
Separate the first correction into the interior coefficient, vanishing terms, constant and drift.
-/
import PolarHeat.PrincipalTrace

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

def ProductGerm.ratio (d : V) (s : ℝ) :=
  quad R q A.val (q+s • d) / (2 * μ0 R q * A.val (q+s • d))

lemma ProductGerm.ratio_smooth (h : StarFlow R G) (d : V) :
    ContDiff ℝ ∞ (A.ratio d) :=
  ((quad_smooth R q A.smooth).div (contDiff_const.mul A.smooth)
    (fun z => (mul_pos (mul_pos two_pos (μ0_pos h q)) (A.pos z)).ne')).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))

namespace LocalData
variable (m : LocalData R G q d) (j : InteriorAt R ((1-ε) • q) G)

def motion (p : ℝ × ℝ) := m.a.one d (p.2,center q d p.1 p.2)

def innerCoeff (R : ι → Factor V) (G : ℝ → V → ℝ) (q d : V) (ε s : ℝ) :=
  Riemann.correction R G ((1-ε) • (q+s • d))

def coefficient (s : ℝ) :=
  (1-ε) * innerCoeff (R := R) G q d ε s + ε * m.motion (ε,s) +
    ε/(1-ε) * A.ratio d s + ε*(1-ε)/(2 * μ0 R q) * quad R q B.val 0 - A.drift d s

set_option maxHeartbeats 500000 in
lemma coefficient_algebra (K C X Y Z F T P a b M : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hM : 0 < M) (hX : 0 < X) :
    K * (b*a/2 * (C * ((a⁻¹)^2 * Y + X * Z - a⁻¹/b * (2*M*F))) +
      M * (C*X*(a*T + b*P))) =
    K * (M*C) * X * (a*T + b*P + b/a * (Y / (2*M*X)) + b*a/(2*M)*Z - F/X) := by
  field_simp
  ring

theorem first_eq (he : 0 < ε) (hl : ε < 1)
    (hk : m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z)) :
    m.first j =ᶠ[𝓝 0] fun s =>
      leading R G q ε * A.val (q+s • d) * m.coefficient A B s := by
  have ht : Tendsto (fun s : ℝ => (s,(0:V))) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [m.principal_axis A B j he hl hk,m.principal_trace A B j he hl hk,
    ht.eventually (m.linear_eq j)] with s hp hh hlin
  rw [first,hh,hlin,hp]
  have hv : spot q d (1-ε) (s,0) = (1-ε) • (q+s • d) := by simp [spot]
  rw [hv]
  exact coefficient_algebra _ _ _ _ _ _ _ _ _ _ _ (sub_pos.mpr hl) he
    (μ0_pos m.flow q) (A.pos _)
end LocalData
end
end PolarHeat.Stratum
