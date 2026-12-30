/-
Extend local quadratic bounds to arbitrary endpoints by shortening both sides of the hinge.
-/
import PolarHeat.ShortHinge

open Filter Metric
open scoped Topology
namespace PolarHeat.Bridge
noncomputable section

variable {X : Type} [MetricSpace X] {a x b y : X} {s : ℝ}

variable [CompactSpace X]

set_option maxHeartbeats 650000 in
theorem rescale_gap (j : Joined X) {U : Set X} (hu : U ∈ 𝓝 b)
    {C : ℝ} (hc : 0 < C) (hh : ∀ a ∈ U, ∀ z ∈ U, ∀ p ∈ U, p ∈ midpoints a z →
      ∀ y ∈ U, gap a z y ≤ C * dist y p ^ 2) :
    ∃ W ∈ 𝓝 b, ∃ c > 0, ∀ p ∈ W, ∀ a z : X, p ∈ midpoints a z →
      ∀ y, c * gap a z y ≤ dist y p ^ 2 := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hu
  let D := diam (Set.univ : Set X) + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos diam_nonneg one_pos
  have hd (u v : X) : dist u v ≤ D := (dist_le_diam_of_mem isCompact_univ.isBounded
    (Set.mem_univ u) (Set.mem_univ v)).trans (le_add_of_nonneg_right zero_le_one)
  let s := min 1 (r / (2*D))
  have hs : 0 < s := by unfold s;positivity
  have hsr : s * (D / 2) ≤ r / 4 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2*D)).mp (show s ≤ r/(2*D) from min_le_right _ _)
    linarith
  let c := min (s/C) ((r/2)^2/(2*D^2))
  have hp : 0 < c := by unfold c;positivity
  refine ⟨ball b (r/2),ball_mem_nhds _ (half_pos hr),c,hp,fun p hp' a z hm y => ?_⟩
  have hi {w : X} (hw : dist w p ≤ r/2) : w ∈ U := hu (mem_ball.mpr
    ((dist_triangle w p b).trans_lt (by rw [mem_ball] at hp';linarith)))
  rcases le_total (dist y p) (r/2) with hy|hy
  · obtain ⟨u,v,h₁,h₂,h₃,h₄⟩ := short_gap j hm hs (show s ≤ 1 from min_le_left _ _)
    have h₅ : s * (dist a z/2) ≤ r/2 :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hd a z) two_pos.le) hs.le).trans
        (by linarith)
    have hout := hh _ (hi (h₁.le.trans h₅)) _ (hi (h₂.le.trans h₅))
      _ (hi (by rw [dist_self];positivity)) h₃ _ (hi hy)
    have hh' := (le_div_iff₀ hc).mp (show c ≤ s/C from min_le_left _ _)
    apply le_of_mul_le_mul_left _ hc
    linarith [mul_le_mul_of_nonneg_right hh' (gap_nonneg a z y),h₄ y]
  have hbound : gap a z y ≤ 2*D^2 := by
    unfold gap energy
    linarith [pow_le_pow_left₀ dist_nonneg (hd a y) 2,
      pow_le_pow_left₀ dist_nonneg (hd y z) 2,sq_nonneg (dist a z)]
  have hb := (le_div_iff₀ (by positivity : 0 < 2*D^2)).mp
    (show c ≤ (r/2)^2/(2*D^2) from min_le_right _ _)
  exact (mul_le_mul_of_nonneg_left hbound hp.le).trans
    (hb.trans (pow_le_pow_left₀ (half_pos hr).le hy 2))
end
end PolarHeat.Bridge
