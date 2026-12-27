/-
Saturation of a family of projections, including coincidences of the endpoint angles.
-/
import FirstFoot.RayWinding
import FirstFoot.ContourRay

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

def rank (v : ℝ) := ⌊v/π⌋

theorem rank_mono : Monotone rank := fun _ _ h =>
  Int.floor_mono (div_le_div_of_nonneg_right h pi_pos.le)

theorem enclosure (v : ℝ) : edge (rank v) ≤ v ∧ v < edge (rank v+1) := by
  unfold edge rank
  constructor
  · exact (le_div_iff₀ pi_pos).mp (Int.floor_le _)
  rw [Int.cast_add, Int.cast_one]
  exact (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one _)

theorem rank_zero {v : ℝ} (hv : 0 ≤ v) (h : v < π) : rank v = 0 :=
  Int.floor_eq_zero_iff.mpr ⟨div_nonneg hv pi_pos.le, (div_lt_one pi_pos).mpr h⟩

theorem sign_rank (v : ℝ) : 0 ≤ parity (rank v)*sin v := by
  obtain ⟨hl,hh⟩ := enclosure v
  rw [sine]
  exact sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hl) (by
    rw [edge_next] at hh
    linarith)

variable {a : ℝ → ℝ} {l r t u x y : ℝ}

def Saturated (a : ℝ → ℝ) (l r u : ℝ) :=
  rank (l-u) ≤ rank (r-u) ∧
  ∃ (S : Finset ℤ) (c : ℤ → ℝ) (h : ℤ → ℤ),
    Grades S c h (rank (l-u)) (rank (r-u)) ∧
    Traces (fun x => a x-u) (expSum S (fun j => (j:ℝ)) c)

theorem enter {v : ℝ} (hv : v < u) (h : u < v+(edge (rank (l-u)+1)-(l-u))) :
    Sector (rank (l-v)) (l-v) := by
  have hm : rank (l-v) = rank (l-u) := by
    refine le_antisymm ?_ (rank_mono (by linarith))
    by_contra! e
    have he := (edge_mono.monotone (show rank (l-u)+1 ≤ rank (l-v) by omega))
    linarith only [h,he,(enclosure (l-v)).1]
  rw [hm]
  exact ⟨by linarith only [hv,(enclosure (l-u)).1],by linarith only [h]⟩

theorem eventually_sector {f : Filter ℝ} {b : ℝ → ℝ} {c : ℝ} {j : ℤ}
    (hf : Tendsto b f (𝓝 c)) (hs : Sector j c) : ∀ᶠ x in f, Sector j (b x) :=
  (hf.eventually (eventually_gt_nhds hs.1)).and (hf.eventually (eventually_lt_nhds hs.2))

theorem no_reverse (hl : Tendsto a atBot (𝓝 l)) (hr : Tendsto a atTop (𝓝 r))
    (hs : ∀ v, |v| < t → Saturated a l r v) (j : ℤ)
    (hxy : x < y) (hu : |u| < t) (hx : edge j + u < a x) (hy : a y < edge j + u) :
    False := by
  obtain ⟨u₀,u₁⟩ := abs_lt.mp hu
  have he : max (max (-t) (a y-edge j)) (max
      (u-(edge (rank (l-u)+1)-(l-u))) (u-(edge (rank (r-u)+1)-(r-u)))) < u := by
    rw [max_lt_iff,max_lt_iff,max_lt_iff]
    exact ⟨⟨u₀,by linarith⟩,by linarith [(enclosure (l-u)).2],by linarith [(enclosure (r-u)).2]⟩
  obtain ⟨v,hv,hv'⟩ := exists_between he
  rw [max_lt_iff,max_lt_iff,max_lt_iff] at hv
  have hl' := eventually_sector (hl.sub_const v) (enter (l := l) hv' (by linarith [hv.2.1]))
  have hr' := eventually_sector (hr.sub_const v) (enter (l := r) hv' (by linarith [hv.2.2]))
  obtain ⟨p,hp,hu'⟩ := (hl'.and (eventually_le_atBot x)).exists
  obtain ⟨q,hq,hv''⟩ := (hr'.and (eventually_ge_atTop y)).exists
  obtain ⟨hmn,S,c,k,hg,ha⟩ := hs v (abs_lt.mpr ⟨hv.1.1,hv'.trans u₁⟩)
  refine ha.directed (j := j) hp hq (fun w i h => hg.bound
    (fun _ _ _ _ h => Int.cast_le.mpr h) hmn h) hu' hxy hv'' ?_ ?_
  · linarith
  linarith [hv.1.2]


end RayCount

end
end HeatKernel.FirstFoot
