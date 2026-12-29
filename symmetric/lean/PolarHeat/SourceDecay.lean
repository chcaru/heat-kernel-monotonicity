/-
Uniform sharp derivative estimates on a flat, also for a source off that flat.
-/
import PolarHeat.SourceBand
import PolarHeat.JetDecay

open Finset Real Filter
open scoped Topology ContDiff

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open Metric PDE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    {x : V} {a b c t u : ℝ} {F G H : ℝ → V → ℝ}

variable {X : Type} [MetricSpace X] [CompactSpace X] {K : ℝ → X → X → ℝ}
  {f : V → X} {o : X}

namespace Spectrum
variable [FiniteDimensional ℝ V]
omit [MetricSpace X] [CompactSpace X] in
lemma trace_family (S : X → Spectrum V ι)
    (hb : ∀ e : ℝ, 0 < e → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, (S z).envelope t ≤ exp (e/(4*t)))
    (l : List V) (e : ℝ) (he : 0 < e) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, ((S z).jet l).envelope t ≤ exp (e/(4*t)) := by
  induction l generalizing e with
  | nil =>
    exact hb e he
  | cons v l ih =>
    have hh := (slopeBound_zero (half_pos he)).mul_const ‖v‖
    rw [zero_mul] at hh
    filter_upwards [shrink_time.eventually (ih (e/4) (by positivity)),
      hh.eventually (gt_mem_nhds one_pos),self_mem_nhdsWithin] with t ht hv hp z
    change 0 < t at hp
    rw [jet]
    refine (((S z).jet l).envelope_step hp v).trans ?_
    refine (mul_le_mul_of_nonneg_left (ht z) (show 0 ≤ (1+2/t)*‖v‖ by positivity)).trans ?_
    rw [← div_le_one (exp_pos _),mul_div_assoc,← exp_sub,
      show e/4/(4*(t/2))-e/(4*t) = -(e/2)/(4*t) by field_simp;ring]
    unfold slopeBound at hv
    linarith

/-- Weight each source by the deficit of its squared distance from
a common upper bound. Interpolation then uses the same exponent
for all sources, even if a different source is chosen at each time. -/
theorem source_decay (S : X → Spectrum V ι) (hf : Continuous f)
    (hb : ∀ e : ℝ, 0 < e → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, (S z).envelope t ≤ exp (e/(4*t)))
    (hu : ∀ e : ℝ, 0 < e → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z y,
      |(S z).profile t y| ≤ exp ((e - dist z (f y)^2)/(4*t)))
    (x : V) (l : List V) (e : ℝ) (he : 0 < e) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z,
      |((S z).jet l).profile t x| ≤ exp ((e - dist z (f x)^2)/(4*t)) := by
  classical
  let B := diam (Set.univ : Set X)
  have H (a b : X) : dist a b ≤ B :=
    dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  let c := B^2+1
  have hc : 0 < c := by unfold c; positivity
  let p (t : ℝ) (z : X) := |((S z).jet l).profile t x| ≤ exp ((e - dist z (f x)^2)/(4*t))
  have sel (t : ℝ) : ∃ z, p t z → ∀ y, p t y := by
    by_cases ht : ∀ y, p t y
    · exact ⟨f x,fun _ => ht⟩
    push Not at ht
    obtain ⟨z,hz⟩ := ht
    exact ⟨z,fun h => (hz h).elim⟩
  choose z hz using sel
  let w (t : ℝ) := exp ((dist (z t) (f x)^2-c)/(4*t))
  let A (t : ℝ) := S (z t)
  have hj (u : List V) (ε : ℝ) (hε : 0 < ε) : LocalRate (field A w u) x (-ε) := by
    filter_upwards [tendsto_fst.eventually (trace_family S hb u ε hε),
      tendsto_fst.eventually self_mem_nhdsWithin] with q hq ht
    change 0 < q.1 at ht
    have hw : w q.1 ≤ 1 := by
      refine exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
      have ha : dist (z q.1) (f x)^2 ≤ B^2 := by gcongr; apply H
      unfold c
      linarith
    rw [field,abs_mul,abs_of_pos (show 0 < w q.1 from exp_pos _),neg_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans
      ((((S (z q.1)).jet u).below_trace ht q.2).trans (hq _))
  have h0 (ε : ℝ) (hε : 0 < ε) : LocalRate (field A w []) x (c-ε) := by
    have ht : Tendsto (fun y => dist (f x) (f y) * (B+B)) (𝓝 x) (𝓝 0) := by
      simpa only [dist_self,zero_mul] using
        (tendsto_const_nhds (x := f x) |>.dist (hf.tendsto x)).mul_const (B+B)
    filter_upwards [tendsto_fst.eventually (hu (ε/2) (half_pos hε)),
      tendsto_fst.eventually self_mem_nhdsWithin,
      tendsto_snd.eventually (ht.eventually (gt_mem_nhds (half_pos hε)))] with q hq hp hd
    change 0 < q.1 at hp
    have ha := mul_le_mul (sub_le_iff_le_add'.mpr (dist_triangle_right (z q.1) (f x) (f q.2)))
      (add_le_add (H (z q.1) (f x)) (H (z q.1) (f q.2)))
      (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
    rw [field,abs_mul,abs_of_pos (show 0 < w q.1 from exp_pos _),jet]
    refine (mul_le_mul_of_nonneg_left (hq (z q.1) q.2) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp (sharp_family A w hc h0 hj l e he)
  filter_upwards [hP] with t ht
  apply hz t
  have h := hPQ ht (mem_of_mem_nhds hQ)
  change |w t * ((S (z t)).jet l).profile t x| ≤ exp (-(c-e)/(4*t)) at h
  rw [abs_mul,abs_of_pos (show 0 < w t from exp_pos _),mul_comm,← le_div_iff₀
    (show 0 < w t from exp_pos _)] at h
  unfold w at h
  rw [← exp_sub,← sub_div,show -(c-e) - (dist (z t) (f x)^2 - c) =
    e - dist (z t) (f x)^2 by ring] at h
  exact h
end Spectrum
end
end PolarHeat
