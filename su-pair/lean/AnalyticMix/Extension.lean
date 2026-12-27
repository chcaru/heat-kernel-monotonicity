/-
The test determines whether a continuous extension exists, regardless
of the value assigned to a divergent Bochner integral.
-/
import AnalyticMix.Continuity
import SmallRanks.Punctured

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat MeasureTheory CommonRay SmallRanks
open scoped Manifold

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {ν : Measure ℝ} {ρ : ℝ → ℝ} {β : ℝ}

def Extends (f : SU n → ℝ) : Prop :=
  ∃ F : SU n → ℝ, Continuous F ∧ ∀ x, x ≠ 1 → F x = f x

theorem Extends.of_continuous {f : SU n → ℝ} (hf : Continuous f) : Extends f :=
  ⟨f,hf,fun _ _ => rfl⟩

theorem no_extension (hn : 2 ≤ n) {f : SU n → ℝ}
    (hd : Tendsto f (𝓝[≠] (1:SU n)) atTop) : ¬ Extends f := by
  letI := punctured hn
  rintro ⟨F,hF,he⟩
  refine hd.not_tendsto (disjoint_nhds_atTop (F 1)).symm ?_
  apply ((hF.tendsto 1).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact he x hx

theorem extension_iff (hn : 2 ≤ n) (hi : Centering n ν ρ) :
    Extends (renormalized ν ρ : SU n → ℝ) ↔ FinitePole n ν :=
  ⟨fun he => by_contra (fun hh => no_extension hn (infinite_limit hn hi hh) he),
    fun hf => Extends.of_continuous (finite_continuous hn hi hf)⟩

theorem to_diagonal (f : SU n → ℝ) (hd : Tendsto f (𝓝[≠] (1:SU n)) atTop)
    (a : SU n) :
    Tendsto (fun p : SU n × SU n => f (p.1⁻¹*p.2))
      (𝓝[{p | p.1 ≠ p.2}] (a,a)) atTop := by
  refine hd.comp (f := fun p : SU n × SU n => p.1⁻¹*p.2) (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
  · have hc : Continuous (fun p : SU n × SU n => p.1⁻¹*p.2) :=
      continuous_fst.inv.mul continuous_snd
    have hh := hc.tendsto (a,a)
    rw [inv_mul_cancel] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact inv_mul_eq_one.not.mpr hp

theorem full_order (h : Axes X) {f : SU n → ℝ} (hf : Classification h f)
    (hm : ∀ x, x ≠ 1 → f x < f 1) (a : SU n) :
    ((∀ R : ℝ, 0 < R → ∀ γ : ℝ → SU n, γ 0 = a → UnitInterval h R γ →
      AntitoneOn (fun r => f (a⁻¹ * γ r)) (Set.Icc 0 R)) ↔ n ≤ 3) ∧
    (StrictlyDecreasing h a (fun x => f (a⁻¹*x)) ↔ n ≤ 3) := by
  have he : (∀ R : ℝ, 0 < R → ∀ γ : ℝ → SU n, γ 0 = a → UnitInterval h R γ →
      AntitoneOn (fun r => f (a⁻¹ * γ r)) (Set.Icc 0 R)) → n ≤ 3 :=
    fun hu => (hf.1 a).1.mp fun _ hR _ h0 hg => (hu _ hR _ h0 hg).mono Set.Ioc_subset_Icc_self
  have hs : n ≤ 3 → StrictlyDecreasing h a (fun x => f (a⁻¹*x)) := by
    intro ht R hR γ h0 hg r hr s hs hrs
    rcases hr.1.eq_or_lt with h | h
    · subst r
      dsimp only
      rw [h0,inv_mul_cancel]
      exact hm _ (hg.away h0 ⟨hrs,hs.2⟩)
    exact ((hf.1 a).2.mpr ht _ hR _ h0 hg) ⟨h,hr.2⟩ ⟨h.trans hrs,hs.2⟩ hrs
  exact ⟨⟨he,fun ht _ hR _ h0 hg => (hs ht _ hR _ h0 hg).antitoneOn⟩,
    ⟨fun ht => he fun _ hR _ h0 hg => (ht _ hR _ h0 hg).antitoneOn,hs⟩⟩

end
end HeatKernel.FirstFoot.AnalyticMix
