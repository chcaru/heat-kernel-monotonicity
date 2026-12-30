/-
Comparison for classical heat equations with forcing on a finite strip.
-/
import PolarHeat.HeatComparison

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

/-- A classical inhomogeneous heat equation on a finite forward strip. -/
structure Forced (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (u f : ℝ → X → ℝ) (t : ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry u) (Set.Icc (0:ℝ) t ×ˢ Set.univ)
  twice : ∀ s ∈ Set.Ioc (0:ℝ) t, Twice E (u s)
  equation : ∀ s ∈ Set.Ioc (0:ℝ) t, ∀ x,
    HasDerivAt (fun r => u r x) (laplacian E (u s) x + f s x) s

theorem Solution.forced (h : Solution E u) (t : ℝ) : Forced E u 0 t where
  continuous := h.continuous.mono (fun z hz => ⟨hz.1.1,hz.2⟩)
  twice _ hs := h.twice _ hs.1
  equation s hs x := by simpa using h.equation s hs.1 x

theorem Forced.sub (h : Forced E u f t) (k : Forced E v g t) :
    Forced E (u-v) (f-g) t where
  continuous := h.continuous.sub k.continuous
  twice _ hs := (h.twice _ hs).sub (k.twice _ hs)
  equation s hs x := by
    change HasDerivAt (fun r => u r x - v r x)
      (laplacian E (fun y => u s y - v s y) x + (f s x - g s x)) s
    rw [laplacian_sub (h.twice s hs) (k.twice s hs)]
    rw [sub_add_sub_comm]
    exact (h.equation s hs x).sub (k.equation s hs x)

variable [CompactSpace X]

theorem Forced.nonpos (h : Forced E u f t) (hf : ∀ s ∈ Set.Ioc (0:ℝ) t, ∀ x, f s x ≤ 0)
    (h₀ : ∀ x, u 0 x ≤ 0)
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
  have hcont : ContinuousOn F S := h.continuous.sub
    (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨s,y⟩,⟨⟨hs₀,hs₁⟩,_⟩,hm⟩ := hs.exists_isMaxOn ⟨_,hx⟩ hcont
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
  have hΔ := laplacian_nonpos (h.twice s ⟨hpos,hs₁⟩) hmax
  have hh := (h.equation s ⟨hpos,hs₁⟩ y).sub ((hasDerivAt_id' s).const_mul ε)
  have hd := hh.comp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_sub s) (by simp)
  have hle := right_nonpos hd (by
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    simp only [Function.comp_apply,zero_add,sub_zero,Pi.sub_apply]
    exact he (s-r) ⟨sub_nonneg.mpr hr.2.le,(sub_le_self _ hr.1.le).trans hs₁⟩ y)
  linarith [hf s ⟨hpos,hs₁⟩ y]

theorem Forced.compare (h : Forced E u f t) (k : Forced E v g t)
    (h₀ : ∀ x, u 0 x ≤ v 0 x) (hb : ∀ s ∈ Set.Ioc (0:ℝ) t, ∀ x, f s x ≤ g s x)
    (ht : 0 ≤ t) (x : X) : u t x ≤ v t x :=
  sub_nonpos.mp ((h.sub k).nonpos (fun s hs y => sub_nonpos.mpr (hb s hs y))
    (fun y => sub_nonpos.mpr (h₀ y)) ht x)
end
end PolarHeat.Riemann
