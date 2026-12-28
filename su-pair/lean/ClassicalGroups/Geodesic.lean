/-
Geodesic decrease on the matrix group. Arclength is tested by isometry
on an entire closed interval. No parametrization theorem is assumed.
-/
import ClassicalGroups.Segments

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t R : ℝ}

def Segment (R : ℝ) (γ : ℝ → M.El) :=
  ∀ s ∈ Set.Icc (0:ℝ) R, ∀ u ∈ Set.Icc (0:ℝ) R, M.dist (γ s) (γ u) = |s-u|

theorem segment_iff (γ : ℝ → M.El) : M.Segment R γ ↔
    letI := M.metric
    Isometry (fun s : Set.Icc (0:ℝ) R => γ s.val) := by
  letI := M.metric
  rw [isometry_iff_dist_eq]
  exact ⟨fun h s u => h s.val s.property u.val u.property,
    fun h s hs u hu => h ⟨s,hs⟩ ⟨u,hu⟩⟩

theorem heat_strict (ht : 0 < t) {γ : ℝ → M.El} (h : M.Segment R γ) :
    StrictAntiOn (fun s => M.heat t (γ 0) (γ s)) (Set.Icc (0:ℝ) R) := by
  intro a ha b hb hab
  have hR := (ha.1.trans_lt hab).trans_le hb.2
  have hg {s} (hs : s ∈ Set.Icc (0:ℝ) R) : M.dist (γ 0) (γ s) = s := by
    rw [h 0 ⟨le_rfl,hR.le⟩ s hs,zero_sub,abs_neg,abs_of_nonneg hs.1]
  have hr := hg (show R ∈ Set.Icc (0:ℝ) R from ⟨hR.le,le_rfl⟩)
  have hn : M.angles (γ 0) (γ R) ≠ 0 := by
    intro he
    rw [dist,he] at hr
    simp at hr
    exact hR.ne hr
  have he {s} (hs : s ∈ Set.Icc (0:ℝ) R) :
      M.heat t (γ 0) (γ s) = M.G.angular t ((s/R) • M.angles (γ 0) (γ R)) := by
    have hh : M.dist (γ 0) (γ R) = M.dist (γ 0) (γ s) + M.dist (γ s) (γ R) := by
      rw [hg hs,hr,h s hs R ⟨hR.le,le_rfl⟩,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hs.2)]
      ring
    rw [M.heat_between ht _ _ _ (hr.symm ▸ hR : 0 < M.dist (γ 0) (γ R)) hh,hg hs,hr]
  have hd {s} (hs : s ∈ Set.Icc (0:ℝ) R) : s/R ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.1 hR.le,(div_le_one hR).mpr hs.2⟩
  dsimp only
  rw [he ha,he hb]
  exact M.G.angular_ray ht (M.angles_bound _ _) hn (hd ha) (hd hb)
    (div_lt_div_of_pos_right hab hR)

theorem every_isometry (ht : 0 < t) (hR : 0 ≤ R) :
    letI := M.metric
    ∀ γ : Set.Icc (0:ℝ) R → M.El, Isometry γ →
    StrictAnti (fun s => M.heat t (γ ⟨0,le_rfl,hR⟩) (γ s)) := by
  letI := M.metric
  intro γ h
  let u := fun s : ℝ => if hs : s ∈ Set.Icc (0:ℝ) R then γ ⟨s,hs⟩ else γ ⟨0,le_rfl,hR⟩
  have he {s} (hs : s ∈ Set.Icc (0:ℝ) R) : u s = γ ⟨s,hs⟩ := dif_pos hs
  have hu : M.Segment R u := (M.segment_iff u).mpr (by
    rw [show (fun s : Set.Icc (0:ℝ) R => u s.val) = γ from funext fun s => he s.property]
    exact h)
  intro a b hab
  have hh := M.heat_strict ht hu a.property b.property hab
  dsimp only at hh
  rwa [he a.property,he b.property,he (s := 0) ⟨le_rfl,hR⟩] at hh
end Model

end Polar
end
end HeatKernel.ClassicalGroups
