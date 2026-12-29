/-
The parabolic maximum principle and uniqueness of solutions on compact manifolds.
-/
import PolarHeat.ClassicalHeat
import PolarHeat.IntrinsicMaximum

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable [CompactSpace X] {u v : ℝ → X → ℝ} {t : ℝ}

theorem Solution.nonpos (h : Solution E u) (h₀ : ∀ x, u 0 x ≤ 0)
    (ht : 0 ≤ t) (x : X) : u t x ≤ 0 := by
  by_contra! hp
  obtain ⟨ε,hε,hsmall⟩ : ∃ ε > (0:ℝ), ε*t < u t x := by
    have hh : Tendsto (fun ε : ℝ => ε*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using! ((tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const t)
    exact ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      (hh.eventually (gt_mem_nhds hp))).exists
  let S : Set (ℝ × X) := Set.Icc (0:ℝ) t ×ˢ Set.univ
  let F (z : ℝ × X) := u z.1 z.2 - ε*z.1
  have hs : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hx : (t,x) ∈ S := ⟨⟨ht,le_rfl⟩,Set.mem_univ _⟩
  have hf : ContinuousOn F S := (h.continuous.mono (fun z hz => ⟨hz.1.1,hz.2⟩)).sub
    (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨s,y⟩,⟨⟨hs₀,hs₁⟩,_⟩,hm⟩ := hs.exists_isMaxOn ⟨_,hx⟩ hf
  have he (r : ℝ) (hr : r ∈ Set.Icc 0 t) (z : X) :
      u r z - ε*r ≤ u s y - ε*s := hm (a := (r,z)) ⟨hr,Set.mem_univ _⟩
  have hpos : 0 < s := by
    rcases hs₀.eq_or_lt with heq | hl
    · change 0 = s at heq
      have hi := he t ⟨ht,le_rfl⟩ x
      rw [← heq] at hi
      linarith [h₀ y]
    exact hl
  have hmax : IsLocalMax (u s) y := Eventually.of_forall
    (fun z => (sub_le_sub_iff_right _).mp (he s ⟨hs₀,hs₁⟩ z))
  have hΔ := laplacian_nonpos (h.twice s hpos) hmax
  have hh := (h.equation s hpos y).sub ((hasDerivAt_id' s).const_mul ε)
  have hd := hh.comp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_sub s) (by simp)
  have hle := right_nonpos hd (by
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    simp only [Function.comp_apply,zero_add,sub_zero,Pi.sub_apply]
    exact he (s-r) ⟨sub_nonneg.mpr hr.2.le,(sub_le_self _ hr.1.le).trans hs₁⟩ y)
  linarith

theorem Solution.compare (hu : Solution E u) (hv : Solution E v)
    (h : ∀ x, u 0 x ≤ v 0 x) (ht : 0 ≤ t) (x : X) : u t x ≤ v t x :=
  sub_nonpos.mp ((hu.sub hv).nonpos (fun y => sub_nonpos.mpr (h y)) ht x)

theorem Solution.unique (hu : Solution E u) (hv : Solution E v)
    (h : ∀ x, u 0 x = v 0 x) (ht : 0 ≤ t) : u t = v t :=
  funext fun x => le_antisymm (hu.compare hv (fun y => (h y).le) ht x)
    (hv.compare hu (fun y => (h y).ge) ht x)

end
end PolarHeat.Riemann
