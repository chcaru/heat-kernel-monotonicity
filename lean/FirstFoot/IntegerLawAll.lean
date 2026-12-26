/-
A canonical law for every integer exponent and its exact symmetries.
-/
import FirstFoot.IntegerReverse

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {j k : ℤ} {t y : ℝ}

variable {A : ℝ → Coeff}

def windingZ (hm : 0 < m) (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1) (j : ℤ) :=
  (cycle_law hm ht hy j).choose

theorem windingZ_spec (hm : 0 < m) (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1) (j : ℤ) :
    LawZ m j t y (coeff m t) (windingZ hm ht hy j) ∧ (windingZ hm ht hy j).Full :=
  (cycle_law hm ht hy j).choose_spec

theorem windingZ_all (hm : 0 < m) (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1) (j : ℤ)
    (ha : Represents m t A) :
    LawZ m j t y A (windingZ hm ht hy j) ∧
    (∀ r, LawZ m j t y A r → r = windingZ hm ht hy j) ∧ (windingZ hm ht hy j).Full := by
  obtain ⟨h,hf⟩ := windingZ_spec hm ht hy j
  have he := h.transport (represents_self m t) ha hy
  exact ⟨he,fun _ hr => hr.unique hm ht he,hf⟩

theorem windingZ_nat (hm : 0 < m) (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1) {p : ℕ} (hp : 0 < p) :
    windingZ hm ht hy p = windingLaw hm hp ht hy :=
  (all_turn_cdf hm hp ht hy (represents_self m t)).2.1 _
    ((lawZ_nat p).mp (windingZ_spec hm ht hy p).1)

theorem windingZ_period (hm : 0 < m) (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1) (j : ℤ) :
    windingZ hm ht hy (j+↑(m+1:ℕ)) = (windingZ hm ht hy j).shift m :=
  (windingZ_spec hm ht hy _).1.unique hm ht ((windingZ_spec hm ht hy j).1.up hm ht hy)

theorem windingZ_reverse (hm : 0 < m) (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1) (j : ℤ) :
    windingZ hm ht (show 1-y ∈ Set.Ioo (0:ℝ) 1 from ⟨sub_pos.mpr hy.2,
      sub_lt_self _ hy.1⟩) (m-j) = (windingZ hm ht hy j).reflectAt m :=
  (windingZ_spec hm ht _ _).1.unique hm ht ((windingZ_spec hm ht hy j).1.reflect hm ht hy.1 hy.2)

end Edge

end
end HeatKernel.FirstFoot
