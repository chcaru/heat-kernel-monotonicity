/-
An absolute error controlled by a vanishing multiple of a positive probe plus the unit preserves either limit.
-/
import PolarHeat.RelativeTesting

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X : Type} [MetricSpace X] {d t : ℝ} {x y : X}

variable [CompactSpace X] {l : StrongDual ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable {J : Type*} {q : Filter J} {ε : J → ℝ} {u v : J → X} {p : J → C(X,ℝ)}

lemma same_limit {f g : J → ℝ} {C L : ℝ}
    (h : ∀ δ > (0:ℝ), ∀ᶠ i in q, |f i - g i| ≤ δ * (g i + C)) :
    Tendsto f q (𝓝 L) ↔ Tendsto g q (𝓝 L) := by
  have step (hb : ∀ᶠ i in q, g i + C ≤ 2*(|L|+1+|C|)) :
      Tendsto (fun i => dist (f i) (g i)) q (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let M := 2*(|L|+1+|C|)
    have hm : 0 < M := by unfold M;positivity
    have hd := half_pos (div_pos hε hm)
    filter_upwards [hb,h _ hd] with i hi hi'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,Real.dist_eq]
    refine hi'.trans_lt ((mul_le_mul_of_nonneg_left hi hd.le).trans_lt ?_)
    calc
      ε / M / 2 * M = ε / 2 := by rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hm.ne']
      _ < ε := half_lt_self hε
  constructor
  · intro hf
    refine tendsto_of_tendsto_of_dist hf (step ?_)
    filter_upwards [hf.eventually (gt_mem_nhds (lt_add_one L)),h _ (by norm_num : (0:ℝ)<1/2)]
      with i hi hb
    linarith only [hi,(abs_le.mp hb).1,le_abs_self L,le_abs_self C]
  intro hg
  have hc := step (by
    filter_upwards [hg.eventually (gt_mem_nhds (lt_add_one L))] with i hi
    linarith [le_abs_self L,le_abs_self C,abs_nonneg L,abs_nonneg C])
  exact tendsto_of_tendsto_of_dist hg (hc.congr' (Eventually.of_forall fun _ => dist_comm _ _))

theorem Relative.limit {b : J → C(X,ℝ)} (h : Relative p b q) (hl : Positive l) {L : ℝ} :
    Tendsto (fun i => l (p i)) q (𝓝 L) ↔ Tendsto (fun i => l (b i)) q (𝓝 L) :=
  same_limit (C:=l 1) (fun _ => h.evaluate hl)

end
end PolarHeat.Riemann.Diffusion
