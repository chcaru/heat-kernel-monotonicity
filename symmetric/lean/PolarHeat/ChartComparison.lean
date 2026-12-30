/-
Two-sided comparison of intrinsic distance with chart distance uniformly in both arguments.
-/
import PolarHeat.MovingNormal

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval
open Shot Metric
variable {U : E × E → C(I,E × E)} {L : E × E → E × E} {A : E → E →L[ℝ] E}
    {P : E × E → E} {G : E → E → Form E} {F : E → E → X}

namespace LocalShot

variable (h : LocalShot E x P L)

omit [IsRiemannianManifold 𝓘(ℝ,E) X] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

include h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem comparable : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in 𝓝 (chartAt E x x,chartAt E x x),
    dist ((chartAt E x).symm q.2) ((chartAt E x).symm q.1) ≤ C * dist q.2 q.1 ∧
    dist q.2 q.1 ≤ C * dist ((chartAt E x).symm q.2) ((chartAt E x).symm q.1) := by
  let a := chartAt E x x
  have ha : paired P (a,0) = (a,a) := Prod.ext rfl h.base.self_of_nhds.1
  have hd := h.inv.regular
  have hz := h.inv.left
  have hi := h.inv.right
  rw [ha] at hd hi
  have he := hz.self_of_nhds
  rw [ha] at he
  have ht := hd.self_of_nhds.continuousAt.tendsto
  rw [he] at ht
  obtain ⟨C,S,hS,hc⟩ := (hd.self_of_nhds.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨B,T,hT,hb⟩ := (h.good.self_of_nhds.2.1.of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  have h₁ : Tendsto (fun q : E × E => (q.1,q.1)) (𝓝 (a,a)) (𝓝 (a,a)) :=
    continuousAt_fst.tendsto.prodMk_nhds continuousAt_fst.tendsto
  have h₂ : Tendsto (fun q : E × E => (q.1,(0:E))) (𝓝 (a,a)) (𝓝 (a,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  refine ⟨(C:ℝ)+B+1,by positivity,?_⟩
  filter_upwards [hi,ht.eventually h.good,continuousAt_fst.eventually h.base,h₂.eventually hz,
    hS,h₁.eventually hS,ht.eventually hT,h₂.eventually hT] with q hq hg hp hl h₃ h₄ h₅ h₆
  have hu : (L q).1 = q.1 := (congrArg Prod.fst hq).trans rfl
  have hw : P (L q) = q.2 := congrArg Prod.snd hq
  have hf := hg.2.2.2.2
  rw [hu,hw] at hf
  rw [paired,hp.1] at hl
  rw [hf]
  constructor
  · have hm := hc.dist_le_mul q h₃ (q.1,q.1) h₄
    rw [hl,Prod.dist_eq,Prod.dist_eq (x := q),hu] at hm
    simp only [dist_self,dist_zero_right,max_eq_right dist_nonneg,max_eq_right (norm_nonneg _)] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (by linarith [B.coe_nonneg]) dist_nonneg)
  have hm := hb.dist_le_mul (L q) h₅ (q.1,0) h₆
  rw [hw,hp.1,Prod.dist_eq (x := L q),hu] at hm
  simp only [dist_self,dist_zero_right,max_eq_right (norm_nonneg _)] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (by linarith [C.coe_nonneg]) (norm_nonneg _))
end LocalShot
end
end PolarHeat.Riemann
