/-
Recover the full vector limit by taking an orthonormal basis of scalar derivatives.
-/
import PolarHeat.ShiftedRay

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {P : Patch V X}
    {q d y x : V} {G : ℝ → V → ℝ} {ε : ℝ}


lemma vector_limit [FiniteDimensional ℝ V] {α : Type} {l : Filter α} {f : α → V}
    {a : V → ℝ} (h : ∀ v : V, Tendsto (fun z => ⟪v,f z⟫) l (𝓝 (a v))) :
    ∃ w : V, Tendsto f l (𝓝 w) := by
  let b := stdOrthonormalBasis ℝ V
  refine ⟨∑ i, a (b i) • b i,?_⟩
  simpa only [b.sum_repr'] using!
    tendsto_finsetSum univ (fun i _ => (h (b i)).smul_const (b i))

namespace Conjugation

variable {h : V → ℝ}

lemma product_ratio (a b c d t y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a*b)⁻¹ * (c*b + a*d + a*b/(2*t)*y) = c/a + (d/b + y/(2*t)) := by
  rw [div_eq_mul_inv (a*b),div_eq_mul_inv y]
  field_simp
  ring

lemma transfer (c : Conjugation P R G h) (g : OffRay R G P.q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ z in P.center ε,
      0 < P.Y (z.1-ε*z.1) z.2 ∧ ∀ v,
      ⟪v,P.logGrad ε z⟫ = D v h (P.q+P.y z.2) / h (P.q+P.y z.2) +
        drift G v (P.endPoint ε z) := by
  filter_upwards [g,at_ray c.local_form,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with ε he hh he'
  filter_upwards [(P.space_limit ε).eventually hh,(P.endpoint_limit he').eventually he.1,
    (P.shrink_time ε).eventually self_mem_nhdsWithin] with z hz hg ht
  have ht₀ : 0 < z.1 - ε*z.1 := by
    rw [← one_mul z.1,← mul_assoc,mul_one,← sub_mul]
    exact mul_pos (sub_pos.mpr he') ht
  obtain ⟨hy,hd⟩ := hz.2.2 z.2 rfl _ ht₀
  have hh₀ := hz.1
  have hg₀ : 0 < G (z.1-ε*z.1) (P.q+P.y z.2) := hg
  refine ⟨by rw [hy];exact mul_pos hh₀ hg₀,fun v => ?_⟩
  simp only [Patch.logGrad,Patch.errorGrad,real_inner_smul_right,inner_add_right,hd,hy,
    drift,Patch.endPoint]
  exact product_ratio _ _ _ _ _ _ hh₀ hg₀

lemma regular [FiniteDimensional ℝ V] (c : Conjugation P R G h) (g : OffRay R G P.q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), P.Regular ε := by
  filter_upwards [g,c.transfer g,at_ray c.local_form,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with ε he ht hc he'
  refine ⟨ht.mono fun _ e => e.1,vector_limit (a := fun v =>
    D v h ((1-ε) • P.q) / h ((1-ε) • P.q) + ampSlope R ((1-ε) • P.q) v) ?_⟩
  intro v
  have hd := (smoothD c.smooth v).continuous
  have hh := (hd.continuousAt.div c.smooth.continuous.continuousAt hc.self_of_nhds.1.ne')
  apply ((hh.tendsto.comp (P.space_limit ε)).add ((he.2 v).comp (P.endpoint_limit he'))).congr'
  exact ht.mono fun z e => (e.2 v).symm

end Conjugation
end
end PolarHeat.Face
