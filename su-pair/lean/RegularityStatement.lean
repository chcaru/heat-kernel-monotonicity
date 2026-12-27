/-
Read main first. One sequence approaching one point on the diagonal
suffices. The two positions can both vary. Along, FinitePole, Extends
and Classification are expanded in the statements below.

All assertions use the atlas, metric and kernel of MetricStatement.
The power-law examples use the heat integral as their definition.
-/
import AnalyticMix

open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns HeatKernel.FirstFoot.MatrixHeat
open HeatKernel.FirstFoot.MetricHeat HeatKernel.FirstFoot.Weyl
open HeatKernel.FirstFoot.CommonRay HeatKernel.FirstFoot.SmallRanks
open HeatKernel.FirstFoot.AnalyticMix
open MeasureTheory Filter Real
open scoped Manifold Topology Matrix.Norms.L2Operator ContDiff

namespace RegularityStatement
noncomputable section

variable {n d : ℕ} {X : Fin d → Mat n} {ν : Measure ℝ} {ρ : ℝ → ℝ}
variable {a b : SU n} {β : ℝ}

theorem main (hn : 2 ≤ n) (h : Axes X) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t)
    (hi : Along a ν ρ) :
    letI := h.atlasData
    let F := renormalized ν ρ (n := n)
    (∀ u v : SU n, u ≠ v → Integrable (fun t => heat t u v - ρ t) ν ∧
      ContMDiffAt (𝓘(ℝ,Params d).prod 𝓘(ℝ,Params d)) 𝓘(ℝ,ℝ) ω
        (fun p : SU n × SU n => F (p.1⁻¹*p.2)) (u,v)) ∧
    Classification h F ∧
    (Extends F ↔ FinitePole n ν) ∧
    (FinitePole n ν → Continuous F ∧ ∀ x, x ≠ 1 → F x < F 1) ∧
    (¬ FinitePole n ν → ∀ u, Tendsto (fun p : SU n × SU n => F (p.1⁻¹*p.2))
      (𝓝[{p | p.1 ≠ p.2}] (u,u)) atTop) := by
  have hc := ((along_iff a).mp hi).centering hn hne hp
  refine ⟨fun u v huv => ⟨(hc.formula hn (inv_mul_eq_one.not.mpr huv)).1,
    translated h (fun _ hx => AnalyticMix.centered hn h hc hx) huv⟩,
    classify_centered hn h hc,extension_iff hn hc,fun hf => ⟨finite_continuous hn hc hf,
    fun _ hx => finite_max hn hc hf hx⟩,fun hd u => ?_⟩
  exact to_diagonal _ (infinite_limit hn hc hd) u

theorem criterion (hn : 2 ≤ n) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t) (a : SU n) :
    (∃ p : ℕ → SU n × SU n, (∀ j, (p j).1 ≠ (p j).2 ∧
      Integrable (fun t => heat t (p j).1 (p j).2 - ρ t) ν) ∧
      Tendsto p atTop (𝓝 (a,a))) ↔
    (∀ b : ℝ, 0 < b → Integrable (fun t => if 1 ≤ t then
      exp (-t*(((n:ℝ)^2-1)/n)) else exp (-b/t)) ν) ∧
    Integrable (fun t => (if 1 ≤ t then 1 else 0) - ρ t) ν :=
  (along_iff a).trans ((local_criterion hn hne hp).1.trans
    ⟨fun h => ⟨h.1.moment,h.2⟩,fun h => ⟨⟨hne,hp,h.1⟩,h.2⟩⟩)

theorem atlas (h : Axes X) :
    letI := h.atlasData
    LieGroup 𝓘(ℝ,Params d) ω (SU n) ∧
    ContMDiff 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) ω (fun u : SU n => u.val) :=
  ⟨analytic_group h,AnalyticMix.inclusion h⟩

theorem analytic (hn : 2 ≤ n) (h : Axes X) (hc : Centering n ν ρ) (hab : a ≠ b) :
    letI := h.atlasData
    ContMDiffAt (𝓘(ℝ,Params d).prod 𝓘(ℝ,Params d)) 𝓘(ℝ,ℝ) ω
      (fun p : SU n × SU n => ∫ t, heat t p.1 p.2 - ρ t ∂ν) (a,b) :=
  translated h (fun _ hx => AnalyticMix.centered hn h hc hx) hab

theorem coordinate (hn : 2 ≤ n) (h : Axes X) (hc : Centering n ν ρ) (hab : a ≠ b) :
    AnalyticAt ℝ (fun z => ∫ t, density t (h.patch (a⁻¹*b) z) - ρ t ∂ν) 0 :=
  AnalyticMix.centered hn h hc (inv_mul_eq_one.not.mpr hab)

theorem order (hn : 2 ≤ n) (h : Axes X) (hc : Centering n ν ρ) :
    let F := renormalized ν ρ (n := n)
    (∀ u, (OrderedOff h u F ↔ n ≤ 3) ∧ (StrictOff h u F ↔ n ≤ 3)) ∧
      (4 ≤ n → Increases h F) :=
  classify_centered hn h hc

theorem absolute (hn : 2 ≤ n) (hc : Centering n ν ρ) (a : SU n) :
    Integrable (fun t => heat t a a - ρ t) ν ↔
      IntegrableOn (fun t : ℝ => t ^ (-(((n^2-1:ℕ):ℝ)/2))) (Set.Ioo 0 1) ν := by
  simp only [heat,inv_mul_cancel]
  exact centering_at_pole hn hc

theorem extension (hn : 2 ≤ n) (hc : Centering n ν ρ) :
    (∃ F : SU n → ℝ, Continuous F ∧
        ∀ x, x ≠ 1 → F x = ∫ t, density t x - ρ t ∂ν) ↔
      IntegrableOn (fun t : ℝ => t ^ (-(((n^2-1:ℕ):ℝ)/2))) (Set.Ioo 0 1) ν :=
  extension_iff hn hc

theorem finite (hn : 2 ≤ n) (hc : Centering n ν ρ) (hf : FinitePole n ν) :
    (∀ u v : SU n, Integrable (fun t => heat t u v - ρ t) ν) ∧
    Continuous (fun p : SU n × SU n => ∫ t, heat t p.1 p.2 - ρ t ∂ν) ∧
    (∀ a b : SU n, a ≠ b → (∫ t, heat t a b - ρ t ∂ν) < ∫ t, heat t a a - ρ t ∂ν) := by
  refine ⟨fun u v => integrable_everywhere hn hc hf (u⁻¹*v),?_,?_⟩
  · exact (finite_continuous hn hc hf).comp
      (show Continuous (fun p : SU n × SU n => p.1⁻¹*p.2) from continuous_fst.inv.mul continuous_snd)
  intro a b hab
  simp only [heat,inv_mul_cancel]
  exact finite_max hn hc hf (inv_mul_eq_one.not.mpr hab)

theorem closed_segments (hn : 2 ≤ n) (h : Axes X) (hc : Centering n ν ρ)
    (hf : FinitePole n ν) (a : SU n) :
    ((∀ R : ℝ, 0 < R → ∀ γ : ℝ → SU n, γ 0 = a → UnitInterval h R γ →
      AntitoneOn (fun r => ∫ t, heat t a (γ r) - ρ t ∂ν) (Set.Icc 0 R)) ↔ n ≤ 3) ∧
    (StrictlyDecreasing h a (fun x => ∫ t, heat t a x - ρ t ∂ν) ↔ n ≤ 3) :=
  full_order h (classify_centered hn h hc) (fun _ hx => finite_max hn hc hf hx) a

theorem divergence (hn : 2 ≤ n) (hc : Centering n ν ρ) (hd : ¬ FinitePole n ν) (a : SU n) :
    Tendsto (fun p : SU n × SU n => ∫ t, heat t p.1 p.2 - ρ t ∂ν)
      (𝓝[{p | p.1 ≠ p.2}] (a,a)) atTop :=
  to_diagonal _ (infinite_limit hn hc hd) a

theorem mellin (hn : 2 ≤ n) (h : Axes X) (hb : 0 < β) (hab : a ≠ b) :
    letI := h.atlasData
    IntegrableOn (fun t => t ^ (β-1) * (heat t a b - 1)) (Set.Ioi (0:ℝ)) ∧
    ContMDiffAt (𝓘(ℝ,Params d).prod 𝓘(ℝ,Params d)) 𝓘(ℝ,ℝ) ω
      (fun p : SU n × SU n => potential β (p.1⁻¹*p.2)) (a,b) ∧
    Classification h (potential β) :=
  ⟨potential_int hn hb (inv_mul_eq_one.not.mpr hab),
    translated h (fun _ hx => mellin_analytic hn h hb hx) hab,classify_power hn h hb⟩

theorem threshold (hn : 2 ≤ n) (hb : 0 < β) :
    (IntegrableOn (fun t => t ^ (β-1) * (density t (1:SU n) - 1)) (Set.Ioi (0:ℝ)) ↔
      ((n^2-1:ℕ):ℝ)/2 < β) ∧
    (Extends (potential β : SU n → ℝ) ↔ ((n^2-1:ℕ):ℝ)/2 < β) ∧
    (((n^2-1:ℕ):ℝ)/2 < β → Continuous (potential β : SU n → ℝ)) ∧
    (β ≤ ((n^2-1:ℕ):ℝ)/2 → Tendsto (potential β) (𝓝[≠] (1:SU n)) atTop) :=
  ⟨at_identity hn hb,mellin_extension hn hb,mellin_continuous hn hb,mellin_divergence hn hb⟩

theorem green (hn : 2 ≤ n) (h : Axes X) (hab : a ≠ b) :
    letI := h.atlasData
    let G := fun g : SU n => ∫ t in Set.Ioi (0:ℝ), density t g - 1
    IntegrableOn (fun t => heat t a b - 1) (Set.Ioi (0:ℝ)) ∧
    ContMDiffAt (𝓘(ℝ,Params d).prod 𝓘(ℝ,Params d)) 𝓘(ℝ,ℝ) ω
      (fun p : SU n × SU n => G (p.1⁻¹*p.2)) (a,b) ∧
    Classification h G ∧
    Tendsto (fun p : SU n × SU n => G (p.1⁻¹*p.2)) (𝓝[{p | p.1 ≠ p.2}] (a,a)) atTop := by
  have hh := mellin hn h zero_lt_one hab
  have he : (potential 1 : SU n → ℝ) = fun g => ∫ t in Set.Ioi (0:ℝ), density t g - 1 := by
    funext g
    simp only [potential,sub_self,rpow_zero,one_mul,Gamma_one,div_one]
  simp only [he,sub_self,rpow_zero,one_mul] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2,to_diagonal _ (green_divergence hn) a⟩

#print axioms main
#print axioms criterion
#print axioms atlas
#print axioms analytic
#print axioms coordinate
#print axioms order
#print axioms absolute
#print axioms extension
#print axioms finite
#print axioms closed_segments
#print axioms divergence
#print axioms mellin
#print axioms threshold
#print axioms green

end
end RegularityStatement
