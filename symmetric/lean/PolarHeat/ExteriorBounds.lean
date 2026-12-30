/-
Quadratic bounds on the value and tangential derivative away from the moving center.
-/
import PolarHeat.ExteriorField
import PolarHeat.ExteriorRate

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

namespace LocalData
variable (m : LocalData R G q d)

variable {ε r : ℝ} (j : InteriorAt R ((1-ε) • q) G)

variable {b : ℝ × V → ℝ}

open Metric

theorem far_estimate (he : 0 < ε) (hl : ε < 1) (b : ContDiffBump (0:ℝ × V)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in atStart (0:ℝ), ∀ x,
      let L := (tsupport m.χ).indicator (fun _ => C*p.1^2) x
      |W R q x * m.farField ε b p.1 p.2 x| ≤ L ∧
      |W R q x * part (m.farField ε b p.1) p.2 x| ≤ L := by
  obtain ⟨C,hC,hc⟩ := m.farBound ε b.contDiff
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp b.eventuallyEq_one.eventuallyEq_nhds
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,atStart_pos,tendsto_fst.eventually (m.exterior_rate he hl hr),
    tendsto_snd.eventually (closedBall_mem_nhds _ hr),
    tendsto_fst.eventually (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))]
    with p hb ht hh hs' ht' x
  dsimp only
  have hmul (a : ℝ) : p.1 * |a| = |p.1 * a| := by rw [abs_mul,abs_of_pos ht]
  rw [m.rem_eq,← mul_le_mul_iff_right₀ ht (b := |W R q x * part _ _ _|),hmul,
    m.rem_part _ _ _ _ b.contDiff ht]
  have hz : 0 ≤ (tsupport m.χ).indicator (fun _ => C*p.1^2) x :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  by_cases hx : x ∈ tsupport m.χ ∧ r ≤ ‖x-center q d ε p.2‖
  · have ha := m.base_nonneg (mul_pos he ht) (mul_lt_of_lt_one_left ht hl) p.2 x
    have h := hh p.2 x hx.1 hx.2
    obtain ⟨h₁,h₂⟩ := hb x hx.1
    rw [Set.indicator_of_mem hx.1,abs_mul,abs_mul,abs_of_nonneg ha]
    refine ⟨(mul_le_mul h h₁ (abs_nonneg _) (by positivity)).trans ?_,
      (mul_le_mul h h₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by decide)) hC.le
  have hf : x ∉ tsupport m.χ ∨
      (b : ℝ × V → ℝ) =ᶠ[𝓝 (p.2,x-center q d ε p.2)] (fun _ => 1) := by
    by_cases hy : x ∈ tsupport m.χ
    · right
      apply hs
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
      exact ⟨by simpa using hs',(lt_of_not_ge (fun h => hx ⟨hy,h⟩)).le⟩
    exact .inl hy
  obtain ⟨h₁,h₂⟩ := m.far_vanish ε b.contDiff p.1 p.2 x hf
  rw [h₁,h₂,mul_zero,abs_zero]
  exact ⟨hz,mul_nonneg ht.le hz⟩
end LocalData
end
end PolarHeat.Stratum
