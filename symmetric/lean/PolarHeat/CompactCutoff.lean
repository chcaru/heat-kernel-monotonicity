/-
Gluing smooth cutoffs on an arbitrary compact set by a finite cover.
-/
import PolarHeat.NormalizeMetric

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {S U : Set E}

def Cuttable (U S : Set E) : Prop :=
  ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, χ y ∈ Set.Icc (0:ℝ) 1) ∧
    HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ ∀ x ∈ S, χ =ᶠ[𝓝 x] fun _ => 1

omit [FiniteDimensional ℝ E] in
lemma Cuttable.union {W : Set E} (hs : Cuttable U S) (hw : Cuttable U W) :
    Cuttable U (S ∪ W) := by
  obtain ⟨χ,hχ,hχb,hχc,ha,hx⟩ := hs
  obtain ⟨ψ,hψ,hψb,hψc,hb,hy⟩ := hw
  let f := fun x => 1 - (1-χ x)*(1-ψ x)
  have h : tsupport f ⊆ tsupport χ ∪ tsupport ψ := by
    intro x hx
    by_contra hh
    rw [Set.mem_union,not_or] at hh
    refine absurd hx ?_
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hh.1,
      notMem_tsupport_iff_eventuallyEq.mp hh.2] with y h₁ h₂
    simp [f,h₁,h₂]
  refine ⟨f,contDiff_const.sub ((contDiff_const.sub hχ).mul (contDiff_const.sub hψ)),
    fun y => ?_,(hχc.union hψc).of_isClosed_subset (isClosed_tsupport _) h,
      h.trans (Set.union_subset ha hb),?_⟩
  · rcases hχb y with ⟨hl,hu⟩
    rcases hψb y with ⟨hl',hu'⟩
    exact ⟨sub_nonneg.mpr (mul_le_one₀ (by linarith) (by linarith) (by linarith)),
      sub_le_self _ (mul_nonneg (by linarith) (by linarith))⟩
  rintro x (hx'|hy')
  · filter_upwards [hx _ hx'] with y he using by simp [f,he]
  filter_upwards [hy _ hy'] with y he using by simp [f,he]

lemma cuttable (hs : IsCompact S) (hu : IsOpen U) (ha : S ⊆ U) : Cuttable U S := by
  refine hs.induction_on (p := Cuttable U) ?_ ?_ (fun _ _ => Cuttable.union) ?_
  · exact ⟨0,contDiff_const,by simp,by simp [HasCompactSupport,tsupport],by simp [tsupport],by simp⟩
  · rintro A B h ⟨χ,h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨χ,h₁,h₂,h₃,h₄,fun _ hx => h₅ _ (h hx)⟩
  intro x hx
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (ha hx))
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨{y | (b : E → ℝ) =ᶠ[𝓝 y] fun _ => 1},mem_nhdsWithin_of_mem_nhds
    b.eventuallyEq_one.eventuallyEq_nhds,b,b.contDiff,
    fun _ => ⟨b.nonneg,b.le_one⟩,b.hasCompactSupport,?_,fun _ h => h⟩
  rwa [b.tsupport_eq]
end
end PolarHeat.Geometry
