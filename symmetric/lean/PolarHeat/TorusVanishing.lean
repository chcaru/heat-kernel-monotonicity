/-
If no one incoming direction eventually rises, then every incoming derivative vanishes at all positive times.
-/
import PolarHeat.TorusAcuteLaw

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

include k

theorem Canonical.slope_id (h : {t | 0 < t ∧ FlatLaw.slope K q v t = 0}.Infinite) :
    ∀ d,(distanceSeries L q v).mass d = 0 := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  have he := (k.slope_zeros q v).resolve_right fun hf => h hf.1
  apply (distanceSeries L q v).zero_iff.mp
  intro s hs
  have hp : 0 < (4*s)⁻¹ := by positivity
  have h₀ := he _ hp
  rw [k.distance hp] at h₀
  have eq := (mul_eq_zero.mp h₀).resolve_left
    (neg_ne_zero.mpr (div_pos (gaussianScale_pos hp) (by positivity)).ne')
  rwa [show (4*(4*s)⁻¹)⁻¹ = s by field_simp] at eq

theorem Canonical.no_incoming (c : Contact L q)
    (h : ¬ ∃ z,Nearest L q z ∧ ∀ᶠ t in atTop, 0 < FlatLaw.slope K q (q-z) t)
    (hz : Nearest L q z) :
    ∀ d,(distanceSeries L q (q-z)).mass d = 0 := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  have hu : ∀ᶠ t in atTop,∀ y,Nearest L q y → FlatLaw.slope K q (q-y) t ≤ 0 := by
    obtain ⟨B,hB,_⟩ := c
    simp_rw [← hB]
    apply (eventually_all_finset B).mpr
    intro y hy
    rcases k.long_sign q (q-y) with he|he|he
    · filter_upwards [eventually_gt_atTop 0] with t ht using (he t ht).le
    · exact he.mono fun _ ht => ht.le
    exact (h ⟨y,(hB _).mp hy,he⟩).elim
  apply k.slope_id
  apply Set.infinite_of_not_bddAbove
  rintro ⟨a,ha⟩
  obtain ⟨t,he,hp,ht⟩ := (hu.and ((eventually_gt_atTop 0).and (eventually_gt_atTop a))).exists
  exact (ha (show t ∈ {s | 0 < s ∧ FlatLaw.slope K q (q-z) s = 0} from
    ⟨hp,c.point hz (_root_.fderiv ℝ (fun y => K t 0 (proj L y)) q) he⟩)).not_gt ht
end
end PolarHeat
