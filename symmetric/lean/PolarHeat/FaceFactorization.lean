/-
On a short tangent line only the ordinary roots enter the principal amplitude.
-/
import PolarHeat.OrdinaryFactor

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

def faceAmp (R : ι → Factor V) (q x : V) :=
  ∏ i ∈ ordinary R q, ratio ⟪(R i).a,x⟫ ^ ((R i).m / 2)

lemma Line.boundary (h : Line R q d) {i} (hi : i ∉ ordinary R q) :
    ⟪(R i).a,q⟫ = 0 ∨ |⟪(R i).a,q⟫| = 1 := by
  by_cases hz : ⟪(R i).a,q⟫ = 0
  · exact Or.inl hz
  exact Or.inr ((h.bounds i).eq_or_lt.resolve_right (fun he =>
    hi (mem_filter.mpr ⟨mem_univ _,abs_pos.mpr hz,he⟩)))

lemma ordinary_near (R : ι → Factor V) (q : V) :
    ∀ᶠ y in 𝓝 q, ∀ i ∈ ordinary R q, 0 < |⟪(R i).a,y⟫| ∧ |⟪(R i).a,y⟫| < 1 := by
  rw [eventually_all]
  intro i
  by_cases hi : i ∈ ordinary R q
  · have hc := (show Continuous (fun y => |⟪(R i).a,y⟫|) by fun_prop).tendsto q
    exact (hc.eventually (Ioo_mem_nhds (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2)).mono fun _ ht _ => ht
  simp [hi]

theorem Line.face_amp (h : Line R q d) :
    ∀ᶠ s : ℝ in 𝓝 0, amp R (q + s • d) = faceAmp R q (q + s • d) := by
  have ht : Tendsto (fun s : ℝ => q+s • d) (𝓝 0) (𝓝 q) := by
    simpa using! (show Continuous (fun s : ℝ => q+s • d) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (ordinary_near R q)] with s hs
  rw [amp,logAmp,exp_sum]
  refine (prod_subset (subset_univ (ordinary R q)) ?_).symm.trans ?_
  · intro i _ hi
    obtain ⟨ha,hb⟩ := incident_value (h.boundary hi)
    simp [inner_add_right,real_inner_smul_right,h.tangent i ha,hb]
  exact prod_congr rfl fun i hi => ratio_eq (hs i hi).1 (hs i hi).2 _

end
end PolarHeat.Stratum
