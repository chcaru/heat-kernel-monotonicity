/-
The pole germ controls every period translate, hence all continuous periodic test functions.
-/
import PolarHeat.TestIntegral
import PolarHeat.PoleGerm

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


variable {G : ℝ → V → ℝ} {f g : V → ℝ}

def Concentrates (L : Submodule ℤ V) (G : ℝ → V → ℝ) : Prop :=
  ∀ x ∉ L, Tendsto (Function.uncurry G) ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 x) (𝓝 0)

lemma concentrates [FiniteDimensional ℝ V] [DiscreteTopology L] (a : PoleGerm L G)
    (p : ∀ t, 0 < t → Periodic L (G t)) : Concentrates L G := by
  intro x hx
  obtain ⟨z,hz⟩ := exists_nearest L x
  have h := a.away _ hz.translate (sub_ne_zero.mpr (fun e => hx (e.symm ▸ hz.1)))
  have he : Tendsto (fun v : ℝ × V => (v.1,v.2-z)) ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 x)
      ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 (x-z)) := tendsto_fst.prodMk (tendsto_snd.sub_const z)
  refine (h.comp he).congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with y hy
  exact p _ hy _ z hz.1

omit [InnerProductSpace ℝ V] in
theorem concentrate_test (h : Concentrates L G) (a : ∀ t, 0 < t → ∀ x, 0 < G t x)
    (hf : Continuous f) (p : Periodic L f) (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x)
    {K : Set V} (hk : IsCompact K) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ K,
    |g x * f x * G t x - f 0 * (g x * G t x)| ≤ δ * (1 + g x * G t x) := by
  apply compact_uniform hk
  intro x _
  have he : ∀ᶠ z in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x, 0 ≤ g z.2 * G z.1 z.2 :=
    (tendsto_fst.eventually self_mem_nhdsWithin).mono fun z ht =>
      mul_nonneg (hg₀ _) (a _ ht _).le
  by_cases hx : x ∈ L
  · have hh : ∀ᶠ y in 𝓝 x, |f y - f 0| < δ := by
      have e : f 0 = f x := by simpa using p x x hx
      rw [e]
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hf.tendsto x) δ hd)
    filter_upwards [he,tendsto_snd.eventually hh] with z hz hy
    rw [mul_right_comm (g z.2),mul_comm _ (f z.2),←sub_mul,abs_mul,abs_of_nonneg hz]
    exact mul_le_mul hy.le (le_add_of_nonneg_left one_pos.le) hz hd.le
  have hh := (((hg.tendsto _).comp tendsto_snd).mul ((hf.tendsto _).comp tendsto_snd)).mul (h x hx)
  have hu := hh.sub (((hg.tendsto _).comp tendsto_snd).mul (h x hx) |>.const_mul (f 0))
  have hv := hu.abs.eventually (gt_mem_nhds (by simpa using hd))
  filter_upwards [he,hv] with z hz hh
  exact hh.le.trans (le_mul_of_one_le_right hd.le (le_add_of_nonneg_right hz))
end
end PolarHeat.Harmonic
