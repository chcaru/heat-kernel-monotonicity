/-
Two strictly interior radii detect a rise as close to the terminal wall as desired.
-/
import FirstFoot.RadialFormula

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {f : ℝ → ℝ} {d : ℕ} {a t y : ℝ}

theorem interior_pair (hd : HasDerivAt f a 1) (ha : 0 < a) (hf : 0 < f 1)
    {b : ℝ} (hb : b < 1) :
    ∃ u v, b < u ∧ 0 < u ∧ u < v ∧ v < 1 ∧ 0 < f u ∧ f u < f v := by
  have he : ∀ᶠ u in 𝓝[<] (1:ℝ), f u < f 1 := by
    have hh := (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)).eventually
      (lt_mem_nhds ha)
    filter_upwards [hh,self_mem_nhdsWithin] with u hu h1
    rw [slope_def_field,div_pos_iff] at hu
    exact sub_neg.mp ((hu.resolve_left fun h => (sub_neg.mpr h1).not_ge h.2.le).1)
  have hp : ∀ᶠ u in 𝓝[<] (1:ℝ), 0 < f u :=
    (hd.continuousAt.eventually (lt_mem_nhds hf)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,h0,h1,h2⟩ := (he.and (hp.and (eventually_mem_set.mpr
    (Ioo_mem_nhdsLT (max_lt hb zero_lt_one))))).exists
  have hv : ∀ᶠ v in 𝓝[<] (1:ℝ), f u < f v :=
    (hd.continuousAt.eventually (lt_mem_nhds hu)).filter_mono nhdsWithin_le_nhds
  obtain ⟨v,hv,h3,h4⟩ := (hv.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT h2))).exists
  exact ⟨u,v,(max_lt_iff.mp h1).1,(max_lt_iff.mp h1).2,h3,h4,h0,hv⟩

def Test (d : ℕ) (t y b : ℝ) :=
  ∃ u v : ℝ, b < u ∧ 0 < u ∧ u < v ∧ v < 1 ∧
    sineProduct d y u ≠ 0 ∧ sineProduct d y v ≠ 0 ∧
    (∃! a : Coeff, Represents d t y u a) ∧ (∃! a : Coeff, Represents d t y v a) ∧
    ∀ a c, Represents d t y u a → Represents d t y v c →
      0 < offWall d t y u a ∧ offWall d t y u a < offWall d t y v c

theorem test (ht : 0 < t) (hy : 0 < y) (hu : y < 1)
    (hp : 0 < (y - 1/((d+1:ℕ):ℝ)) * deriv (Mixed.profile (d+1) t) y)
    {b : ℝ} (hb : b < 1) : Test d t y b := by
  have h1 : 0 < onRay d ht y 1 := by
    rw [onRay_one]
    exact Mixed.positive (Nat.succ_pos _) ht hy hu
  obtain ⟨u,v,hb',h0,h2,h3,ha,hc⟩ := interior_pair (radial_derivative d ht hy hu) hp h1 hb
  have hw (s : ℝ) : ∃! a, Represents d t y s a :=
    ⟨_,represents d ht y s,fun _ h => h.unique (represents d ht y s)⟩
  refine ⟨u,v,hb',h0,h2,h3,sineProduct_ne _ hy hu h0 (h2.trans h3),
    sineProduct_ne _ hy hu (h0.trans h2) h3,hw u,hw v,?_⟩
  intro a c hA hB
  rw [← formula ht (h2.trans h3).ne hA,← formula ht h3.ne hB]
  exact ⟨ha,hc⟩

end Radial

end
end HeatKernel.FirstFoot
