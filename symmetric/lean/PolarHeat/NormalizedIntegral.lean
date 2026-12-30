/-
Normalize the conjugated integral to a unit leading coefficient.
-/
import PolarHeat.FaceCoefficient
import PolarHeat.StratumJet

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

lemma Expansion.value {p b : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (h : Expansion u p b) :
    Tendsto (fun t => u t 0) (𝓝[>] (0:ℝ)) (𝓝 (p 0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hv := ((ht.mul h.at_zero.self_of_nhds.1).add_const (p 0))
  rw [zero_mul,zero_add] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hp
  rw [mul_div_cancel₀ _ (show t ≠ 0 from (show 0 < t from hp).ne'),sub_add_cancel]

namespace LocalData
variable (m : LocalData R G q d) (j : InteriorAt R ((1-ε) • q) G)

def normalized (k : ℝ) (t s : ℝ) :=
  (k * A.val (q+s • d))⁻¹ * m.initial t s

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma cancel_leading (d : V) (k : ℝ) (hk : 0 < k) :
    ContDiff ℝ ∞ (fun s : ℝ => (k * A.val (q+s • d))⁻¹) :=
  (contDiff_const.mul (A.smooth.comp
    (contDiff_const.add (contDiff_id.smul contDiff_const)))).inv
      (fun _ => (mul_pos hk (A.pos _)).ne')

def HasCoefficient (k : ℝ) (b : ℝ → ℝ) :=
  0 < k ∧ Expansion (m.normalized A k) (fun _ => 1) b

include j in
theorem normalize (he : 0 < ε) (hl : ε < 1)
    (hk : m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z))
    (hx : Expansion m.initial (m.zeroTerm j) (m.first j)) :
    m.HasCoefficient A (leading R G q ε) (m.coefficient A B) := by
  have hk' := leading_pos j he hl m.flow
  refine ⟨hk', (hx.mul_left (cancel_leading A d _ hk').contDiffAt).congr
    (Eventually.of_forall (fun _ => rfl)) ?_ ?_⟩
  · filter_upwards [m.zeroTerm_eq A B j he hl hk] with s hs
    rw [hs,inv_mul_cancel₀ (mul_pos hk' (A.pos _)).ne']
  filter_upwards [m.first_eq A B j he hl hk] with s hs
  rw [hs,inv_mul_cancel_left₀ (mul_pos hk' (A.pos _)).ne']
end LocalData
end
end PolarHeat.Stratum
