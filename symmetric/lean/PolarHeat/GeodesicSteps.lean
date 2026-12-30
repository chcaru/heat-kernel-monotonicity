/-
Propagation of an initial geodesic germ by point symmetries on a compact parameter interval.
-/
import PolarHeat.Symmetry
import PolarHeat.SymmetricManifold

open Filter Metric
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X] {γ δ : ℝ → X} {d u : ℝ}

theorem Geodesic.step (hg : Geodesic d γ) (S : Symmetries X) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      S.flip (γ (t-u)) (γ (t-2*u)) = γ t := by
  let P := {p : ℝ × ℝ | S.flip (γ (p.1-p.2)) (γ (p.1-2*p.2)) = γ p.1}
  have hm (t : ℝ) : (t,0) ∈ interior P := by
    obtain ⟨r,hr,hh⟩ := hg t
    have ha : Continuous (fun p : ℝ × ℝ => p.1-p.2) := by fun_prop
    have hb : Continuous (fun p : ℝ × ℝ => p.1-2*p.2) := by fun_prop
    have hc : Continuous (fun p : ℝ × ℝ => 2*(|p.2| * d)) := by fun_prop
    rw [mem_interior_iff_mem_nhds]
    apply show (∀ᶠ p in 𝓝 (t,0), p ∈ P) → P ∈ 𝓝 (t,0) from id
    filter_upwards [continuousAt_fst.eventually (ball_mem_nhds t hr),
      (ha.tendsto (t,0)).eventually (isOpen_ball.mem_nhds (show t-0 ∈ ball t r by simpa using hr)),
      (hb.tendsto (t,0)).eventually (isOpen_ball.mem_nhds (show t-2*0 ∈ ball t r by simpa using hr)),
      (hc.tendsto (t,0)).eventually (gt_mem_nhds (show 2*(|(0:ℝ)| * d) < S.r by simpa using S.positive))]
      with p ht h₁ h₂ he
    apply S.reverse
    · rw [hh _ h₁ _ h₂,show p.1-p.2-(p.1-2*p.2) = p.2 by ring]
      exact he
    · rw [hh _ h₁ _ ht,hh _ h₁ _ h₂,show p.1-p.2-p.1 = -p.2 by ring,
        show p.1-p.2-(p.1-2*p.2) = p.2 by ring,abs_neg]
    rw [hh _ h₁ _ h₂,hh _ h₂ _ ht,show p.1-p.2-(p.1-2*p.2) = p.2 by ring,
      show p.1-2*p.2-p.1 = -(2*p.2) by ring,abs_neg,abs_mul,abs_of_pos two_pos]
    ring
  obtain ⟨A,B,_,hb,h₁,h₂,h₃⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) (isCompact_singleton (x := (0:ℝ)))
    (isOpen_interior (s := P)) (by
      rintro ⟨t,s⟩ ⟨_,hs⟩
      have h : s = 0 := hs
      subst s
      exact hm t)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hb.mem_nhds (h₂ rfl))] with u hu t ht
  have hv := interior_subset (h₃ (show (t,u) ∈ A ×ˢ B from ⟨h₁ ht,hu⟩))
  exact hv

theorem Geodesic.continue (hg : Geodesic d γ) (hδ : Geodesic d δ) (S : Symmetries X)
    (h₀ : γ 0 = δ 0) (he : γ =ᶠ[𝓝[>] 0] δ) : γ 1 = δ 1 := by
  obtain ⟨r,hr,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨u,⟨hu,hl⟩,ha,hb⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Set.Ioo (0:ℝ) (r/2) from Ioo_mem_nhdsGT (half_pos hr)).and
      ((hg.step S).and (hδ.step S))).exists
  refine scaled_induction (P := fun t => γ t = δ t) hu ?_ ?_ _ (by simp : (1:ℝ) ∈ Set.Icc 0 1)
  · intro t ht ht'
    rcases ht.1.eq_or_lt with h|h
    · rwa [← h]
    exact he ⟨h,by linarith⟩
  intro t ht _ hv hw
  rw [← ha t ht,← hb t ht,hv,hw]
end
end PolarHeat.Riemann
