/-
One small exponential rate controls both the edge velocity,
with arbitrarily small constant near time zero, and the radial
second derivative throughout a fixed neighborhood of the foot.
-/
import JointRays.Weight

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

def Light (d : ℕ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝[<] (projection d),
    ∀ t ∈ Set.Ioo (0:ℝ) δ,
    velocity (by omega) (tangentEdge d) t (endpoint d y) ≤ ε * envelope (d+2) b t

def Curved (d : ℕ) (b : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∃ l ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ y in 𝓝[<] (projection d),
    ∀ r ∈ Set.Icc l 1, ∀ t, 0 < t →
    |bending (by omega) (axis d y) t (onAxis d y r)| ≤ M * envelope (d+2) b t

theorem light_general {X : Type} [TopologicalSpace X] {F : ℝ → X → ℝ}
    {g : ℝ → X} {p c : ℝ} (hg : Continuous g)
    (hh : Tendsto (fun v : ℝ × X => F v.1 v.2 / damp c v.1)
      ((𝓝[>] 0) ×ˢ 𝓝 (g p)) (𝓝 0)) (n : ℕ) (hb : b ≤ c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝[<] p,
      ∀ t ∈ Set.Ioo (0:ℝ) δ, F t (g y) ≤ ε * envelope n b t := by
  obtain ⟨S,hS,U,hU,hu⟩ := mem_prod_iff.mp (hh.eventually (gt_mem_nhds hε))
  obtain ⟨a,ha,has⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  refine ⟨min a 1,lt_min ha zero_lt_one,?_⟩
  have hu' : ∀ᶠ y in 𝓝 p, g y ∈ U := (hg.continuousAt (x := p)) hU
  filter_upwards [hu'.filter_mono nhdsWithin_le_nhds] with y hy
  intro t ht
  obtain ⟨ht',ht''⟩ := lt_min_iff.mp ht.2
  have hh' : F t (g y) / damp c t < ε :=
    hu (show (t,g y) ∈ S ×ˢ U from ⟨has ⟨ht.1,ht'⟩,hy⟩)
  refine ((div_lt_iff₀ (damp_pos _ _)).mp hh').le.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  simpa only [envelope,if_neg ht''.not_ge] using envelope_order n hb ht.1

theorem light_rate (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ b ≤ c, Light d b := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have he := endpoint_ne d (show projection d ∈ Set.Ioo (0:ℝ) 1 from ⟨hp,by linarith⟩)
  obtain ⟨c,hc,hh⟩ := early_velocity (show 0 < d+2 by omega) (edge_tangent d) _ he
  exact ⟨c,hc,fun b hb ε hε => light_general (p := projection d)
    (F := velocity (by omega) (tangentEdge d)) (endpoint_cont d) hh (d+2) hb hε⟩

theorem curved_rate (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ b ≤ c, Curved d b := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have he := endpoint_ne d (show projection d ∈ Set.Ioo (0:ℝ) 1 from ⟨hp,by linarith⟩)
  obtain ⟨c,hc,U,hU,a,ha,he'⟩ := axis_early d _ he
  obtain ⟨C,hC,hl⟩ := axis_far d ha.1
  obtain ⟨l,h₁,h₂⟩ := strip d hU
  let M := max 1 (C * exp (c/a))
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨c,hc,fun b hb => ⟨M,zero_le_one.trans hM,l,h₁,?_⟩⟩
  filter_upwards [h₂.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT hp] with y hy hh
  intro r hr t ht
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hh.1.le,hh.2.le.trans (by linarith)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (envelope_order (d+2) hb ht) (zero_le_one.trans hM))
  rcases lt_or_ge t a with h|h
  · rw [envelope,if_neg (h.trans_le ha.2).not_ge]
    exact (he' t ⟨ht,h⟩ y hy' _ (hy r hr)).trans (le_mul_of_one_le_left (damp_pos _ _).le hM)
  refine (hl _ h _ hy' _).trans ((mul_le_mul_of_nonneg_left
    (compare_fast (by omega : 2 ≤ d+2) ha.1 hc h) hC).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (envelope_pos _ _ _).le

theorem controlled (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ b ≤ c, Light d b ∧ Curved d b := by
  obtain ⟨x,hx,h⟩ := light_rate hd
  obtain ⟨y,hy,k⟩ := curved_rate hd
  exact ⟨min x y,lt_min hx hy,fun b hb =>
    ⟨h b (le_min_iff.mp hb).1,k b (le_min_iff.mp hb).2⟩⟩

end
end HeatKernel.FirstFoot.JointRays
