/-
The CDF at any integer exponent in the original row labels.
-/
import FirstFoot.IntegerTail

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {j k : ℤ} {t y : ℝ}

variable {q q' : IntegerLaw} {A : ℝ → Coeff}

def LawZ (m : ℕ) (j : ℤ) (t y : ℝ) (A : ℝ → Coeff) (q : IntegerLaw) :=
  ∃ Y, Lower m t Y ∧ ∀ i, HasDerivAt (fun u => tailZ j (A u) (Y i)) (-q.cdf i) y

theorem LawZ.cdf (h : LawZ m j t y A q) (hm : 0 < m) (ht : 0 < t) {Y : Coeff}
    (hY : Lower m t Y) (i : ℤ) :
    HasDerivAt (fun u => tailZ j (A u) (Y i)) (-q.cdf i) y := by
  obtain ⟨Z,hz,he⟩ := h
  rw [(lower_exists_unique hm ht).unique hY hz]
  exact he i

theorem LawZ.unique (h : LawZ m j t y A q) (hm : 0 < m) (ht : 0 < t)
    (h' : LawZ m j t y A q') : q = q' := by
  obtain ⟨Y,hY,he⟩ := h'
  exact cdf_ext fun i => neg_injective ((h.cdf hm ht hY i).unique (he i))

theorem LawZ.transport {B : ℝ → Coeff} (h : LawZ m j t y A q)
    (ha : Represents m t A) (hb : Represents m t B) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    LawZ m j t y B q := by
  obtain ⟨Y,hY,he⟩ := h
  refine ⟨Y,hY,fun i => (he i).congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
  obtain ⟨a,ha',hae⟩ := ha u hu.1 hu.2
  obtain ⟨b,hb',hbe⟩ := hb u hu.1 hu.2
  rw [hae,hbe,tailZ_scale _ _ _ ha',tailZ_scale _ _ _ hb']

theorem lawZ_nat (p : ℕ) : LawZ m p t y A q ↔ IndexedLaw m p t y A q := by
  simp only [LawZ,IndexedLaw,tailZ,tailAt,Int.cast_natCast]

end Edge

end
end HeatKernel.FirstFoot
