/-
Derive a global quadratic bound at every minimizing midpoint by applying heat positivity to small configurations.
-/
import PolarHeat.HeatChordLocal
import PolarHeat.MidpointScale

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


namespace Bridge

def triangleSum (a x y : X) := dist a x ^ 2 + dist a y ^ 2 + dist x y ^ 2
def spokeSum (b a x y : X) := dist b a ^ 2 + dist b x ^ 2 + dist b y ^ 2

variable {α : ℝ}

lemma contract_three (D : RadialMetric R T) (hα : α ≤ 1)
    (ht : 0 < t) (a x y b : X)
    (h : ∀ u v w, dist b u ≤ t/2 → dist b v ≤ t/2 → dist b w ≤ t/2 →
      (1-α)*triangleSum u v w ≤ 3*(1+α)*spokeSum b u v w) :
    (1-α)*triangleSum a x y ≤ 3*(1+α)*spokeSum b a x y := by
  have hf : Tendsto fraction atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he (z : X) : ∀ᶠ n in atTop, fraction n * dist b z ≤ t/2 := by
    have ht' := hf.mul_const (dist b z)
    rw [zero_mul] at ht'
    exact (ht'.eventually (gt_mem_nhds (half_pos ht))).mono fun _ hv => hv.le
  obtain ⟨n,ha,hx,hy⟩ := ((he a).and ((he x).and (he y))).exists
  obtain ⟨f,h₁,h₂⟩ := contraction D b n
  have hn : 0 < fraction n := by unfold fraction;positivity
  have hu := h (f a) (f x) (f y) (by rwa [h₁]) (by rwa [h₁]) (by rwa [h₁])
  have hp (u v : X) : fraction n^2*dist u v^2 ≤ dist (f u) (f v)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h₂ u v) _
  have hq : fraction n^2*triangleSum a x y ≤ triangleSum (f a) (f x) (f y) := by
    unfold triangleSum
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add (hp a x) (hp a y)) (hp x y)
  have hs : spokeSum b (f a) (f x) (f y) = fraction n^2*spokeSum b a x y := by
    simp only [spokeSum,h₁,mul_pow,mul_add]
  rw [hs] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  rw [mul_left_comm,mul_left_comm _ (3*(1+α))]
  exact (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hα)).trans hu

variable [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
attribute [local instance] LaplaceData.normed LaplaceData.hilbert LaplaceData.finite
open Walk

/-- A metric four-point inequality obtained by taking the small-time limit of heat chords. -/
theorem quadrilateral (p : LaplaceData μ K) (D : RadialMetric R T) (a x y b : X) :
    triangleSum a x y ≤ 3 * spokeSum b a x y := by
  obtain ⟨o,D₀,B,r,e⟩ := p.estimates
  let δ (t : ℝ) := (1+4*B)*t
  have ht : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id] using!
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul (1+4*B)
  have h₀ := ((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const (triangleSum a x y)
  have h₁ := (((tendsto_const_nhds (x := (1:ℝ))).add ht).const_mul 3).mul_const (spokeSum b a x y)
  rw [sub_zero,one_mul] at h₀
  rw [add_zero,mul_one] at h₁
  apply le_of_tendsto_of_tendsto h₀ h₁
  filter_upwards [e.chord_bound p.kernel,e.same_diag p.kernel,
    ht.eventually (gt_mem_nhds one_pos),self_mem_nhdsWithin] with t hb hd hε ht
  refine contract_three D hε.le ht a x y b ?_
  intro u v w hu hv hw
  have hd' {i j : X} (hi : dist b i ≤ t/2) (hj : dist b j ≤ t/2) :
      (1-δ t)*dist i j^2 ≤ chord K t o i j := by
    have h := (abs_le.mp (hb i j (by linarith [dist_triangle_left i j b]))).1
    unfold δ
    linarith
  have hu' {i : X} (hi : dist b i ≤ t/2) :
      chord K t o b i ≤ (1+δ t)*dist b i^2 := by
    have h := (abs_le.mp (hb b i (by linarith [dist_nonneg (x := b) (y := i)]))).2
    unfold δ
    linarith
  rw [triangleSum,spokeSum,mul_add,mul_add _ (dist u v ^ 2),mul_assoc 3,
    mul_add (1+δ t),mul_add (1+δ t)]
  exact (add_le_add (add_le_add (hd' hu hv) (hd' hu hw)) (hd' hv hw)).trans
    ((chord_quad p.resolution ht (p.kernel.pos t ht o o) hd u v w b).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hu' hu) (hu' hv)) (hu' hw)) (by norm_num)))

theorem midpoint_upper (p : LaplaceData μ K) (D : RadialMetric R T)
    (hb : b ∈ midpoints a x) (y : X) : gap a x y ≤ 3 * dist y b ^ 2 := by
  have h := quadrilateral p D a x y b
  rw [triangleSum,spokeSum,dist_comm b a,hb.1,hb.2,dist_comm b y,dist_comm x y] at h
  unfold gap energy
  linarith
end Bridge
end
end PolarHeat
