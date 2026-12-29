/-
Agreement with the distance Gaussian in the metric of the quotient, uniformly through cell walls.
-/
import PolarHeat.FlatSuppression
import PolarHeat.GaussianControl

open Finset Real Filter
open scoped Topology

namespace PolarHeat.FlatLaw
noncomputable section

open scoped RealInnerProductSpace


open Module MeasureTheory

variable {ι : Type} [Fintype ι]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b : Basis ι ℝ V) {s t : ℝ}


omit [MeasurableSpace V] [BorelSpace V] in
lemma bound : ∃ d : ℝ, 0 < d ∧ ∀ x, InCell (periods b) x →
    ∀ z : periods b, z ≠ 0 → d ≤ ‖x-z‖^2 := by
  by_cases h : periods b = ⊥
  · exact ⟨1,one_pos,fun _ _ z hn => (hn (Subtype.ext
      (show (z:V) = 0 by simpa [h] using z.property))).elim⟩
  obtain ⟨r,hr⟩ := exists_minimum h
  refine ⟨r/2,half_pos hr.pos,fun x hx z hn => ?_⟩
  have hl := hr.lower _ z.property (fun e => hn (Subtype.ext e))
  have hu : ‖(z:V)‖ ≤ 2*‖x-z‖ := by
    have he := norm_sub_le x (x - z)
    rw [sub_sub_cancel] at he
    have hj := hx.2 _ z.property
    rw [sub_zero] at hj
    linarith
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2]

lemma control : Walk.Control (heat b) (scale b) 1 := by
  classical
  obtain ⟨d,hd,h⟩ := bound b
  filter_upwards [missing b hd,self_mem_nhdsWithin] with t hm ht p q
  change 0 < t at ht
  let x := lift (periods b) (q-p)
  have hx : InCell (periods b) x := (short_lift _).choose_spec.2
  have he : ‖x‖ = dist p q := by
    rw [← cell_dist.mp hx,show proj (periods b) x = q-p from
      (short_lift _).choose_spec.1,dist_eq_norm']
  let f (z : periods b) := bell (4*t)⁻¹ (x-z)
  have hf : Summable f := gaussian_sum _ _ (by positivity)
  have hz : f 0 = Walk.bump t p q := by
    simp only [f,bell,ZeroMemClass.coe_zero,sub_zero,he,Walk.bump]
    congr 1;ring
  let g (z : periods b) := if z = 0 then f 0 else 0
  have hg : HasSum g (f 0) := hasSum_ite_eq _ _
  have hl := hm x (fun z => f z - g z) (hf.sub hg.summable) (by
    intro z
    by_cases hn : z = 0
    · exact Or.inl (by simp [g,hn])
    exact Or.inr ⟨by simp [g,hn,f],h x hx z hn⟩)
  have hu : 0 ≤ ∑' z,(f z - g z) := tsum_nonneg fun z => by
    by_cases hn : z = 0
    · simp [g,hn]
    simp [g,hn,f,bell,(exp_pos _).le]
  rw [hf.tsum_sub hg.summable,hg.tsum_eq,hz] at hl hu
  change |scale b t * (∑' z,f z) - _| ≤ _
  rw [← mul_sub,abs_of_nonneg (mul_nonneg (scale_pos b ht).le hu)]
  exact hl.trans (by nlinarith [mul_pos ht (pos b (show 0 < 2*t by positivity) p q)])


lemma tail : Walk.Tail (heat b) := by
  intro δ hd ε he
  have ht : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) ((continuous_id.pow 2).tendsto 0))
  filter_upwards [missing b (pow_pos hd 2),ht.eventually_lt_const he,self_mem_nhdsWithin]
    with t hm hp ht p q h
  change 0 < t at ht
  let x := lift (periods b) (q-p)
  have hx : InCell (periods b) x := (short_lift _).choose_spec.2
  have hi : δ ≤ ‖x‖ := by
    rw [← cell_dist.mp hx,show proj (periods b) x = q-p from (short_lift _).choose_spec.1,
      ← dist_eq_norm']
    exact h
  refine (hm x _ (gaussian_sum (periods b) x (show 0 < (4*t)⁻¹ by positivity)) ?_).trans hp.le
  intro z
  have hj := hx.2 _ z.property
  rw [sub_zero] at hj
  exact Or.inr ⟨rfl,pow_le_pow_left₀ hd.le (hi.trans hj) 2⟩
end
end PolarHeat.FlatLaw
