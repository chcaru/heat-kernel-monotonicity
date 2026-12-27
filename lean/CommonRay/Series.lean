/-
Any positive displacement tending to zero and any positive width
of smaller order give an explicit sequence, independent of the time
cutoff or the choice of measure.
-/
import CommonRay.Wedge
import CommonRay.Arc

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {ν : Measure ℝ} {ι : Type} {F : ι → SU (d+2) → ℝ} {w : ι → ℝ}

variable {u v : ℕ → ℝ}

def Works (d : ℕ) {ι : Type} (F : ι → SU (d+2) → ℝ) (w : ι → ℝ) (u v : ℕ → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
    projection d-u k ∈ Set.Ioo (0:ℝ) 1 ∧ 1-v k ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ i,
      let f := fun s => F i (onAxis d (projection d-u k) s)
      (∀ r ∈ Set.Icc (1-v k) 1, c*u k*w i ≤ deriv f r) ∧ StrictMonoOn f (Set.Icc (1-v k) 1)

theorem approaching (d : ℕ) (hp : ∀ k, 0 < u k) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k => projection d-u k) atTop (𝓝[<] (projection d)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa only [sub_zero] using hu.const_sub (projection d),
    Eventually.of_forall (fun i => sub_lt_self _ (hp i))⟩

theorem Terminal.works (hf : Terminal d F w) (hw : ∀ i, 0 < w i)
    (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k) (ht : Tendsto u atTop (𝓝 0))
    (hs : Tendsto (fun k => v k/u k) atTop (𝓝 0)) : Works d F w u v := by
  obtain ⟨c,hc,B,hB,hh⟩ := hf
  refine ⟨c,hc,?_⟩
  filter_upwards [(approaching d hu ht).eventually hh,hs.eventually (gt_mem_nhds hB)]
    with k hk hq
  simp only [sub_sub_cancel] at hk
  have he : v k < B*u k := (div_lt_iff₀ (hu k)).mp hq
  have hb := sub_le_sub_left he.le (1:ℝ)
  refine ⟨hk.1,⟨hk.2.1.trans_le hb,sub_lt_self _ (hv k)⟩,fun i => ?_⟩
  have ha := fun r (hr : r ∈ Set.Icc (1-v k) 1) => hk.2.2 i r ⟨hb.trans hr.1,hr.2⟩
  exact ⟨ha,mono (fun r hr => (mul_pos (mul_pos hc (hu k)) (hw i)).trans_le (ha r hr))⟩

def spacing (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

theorem spacing_pos (k : ℕ) : 0 < spacing k := by unfold spacing; positivity

theorem spacing_limit : Tendsto spacing atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem Terminal.rational (hf : Terminal d F w) (hw : ∀ i, 0 < w i) :
    Works d F w spacing (fun k => spacing k ^ 2) := by
  refine hf.works hw spacing_pos (fun k => pow_pos (spacing_pos k) _) spacing_limit ?_
  have he : (fun k => spacing k ^ 2 / spacing k) = spacing := funext fun k => by
    rw [sq,mul_div_cancel_right₀ _ (spacing_pos k).ne']
  rw [he]
  exact spacing_limit

end
end HeatKernel.FirstFoot.CommonRay
