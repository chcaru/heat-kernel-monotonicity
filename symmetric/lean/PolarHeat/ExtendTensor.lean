/-
Extend a metric from a neighborhood of a compact set while preserving its germ there.
-/
import PolarHeat.CompactCutoff
import PolarHeat.CutoffBounds

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {S U : Set E}

lemma truncate (hs : IsCompact S) (hu : IsOpen U) (ha : S ⊆ U) (hz : 0 ∈ S) :
    ∃ χ : E → ℝ, Truncation χ ∧ tsupport χ ⊆ U ∧ ∀ x ∈ S, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨χ,hχ,hb,hc,hs',hx⟩ := cuttable hs hu ha
  exact ⟨χ,⟨hχ,fun x => (hb x).1,fun x => (hb x).2,hx _ hz,hc⟩,hs',hx⟩

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem normalize_on (hg : ContDiff ℝ ∞ g) (ho : g 0 = innerSL ℝ)
    (hs : IsCompact S) (hz : 0 ∈ S) (hu : IsOpen U) (ha : S ⊆ U)
    (hp : ∀ a ∈ U, Positive (g a)) :
    ∃ G, Normalized G ∧ ∀ x ∈ S, G =ᶠ[𝓝 x] g := by
  obtain ⟨b,hb,hc,hs'⟩ := truncate hs hu ha hz
  let G := fun a => b a • g a + (1-b a) • (innerSL ℝ : Form E)
  have he (x) (hx : x ∈ S) : G =ᶠ[𝓝 x] g := by
    filter_upwards [hs' _ hx] with a h
    ext u v
    simp only [G,show b a = 1 from h,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      sub_self,zero_mul,one_mul,add_zero]
  refine ⟨G,⟨?_,?_,(he _ hz).self_of_nhds.trans ho⟩,he⟩
  · rw [← contDiffOn_univ,contDiffOn_clm_apply]
    intro u
    rw [contDiffOn_clm_apply]
    intro v
    exact ((hb.smooth.mul ((hg.clm_apply (contDiff_const (c := u))).clm_apply
      (contDiff_const (c := v)))).add ((contDiff_const.sub hb.smooth).mul
        (contDiff_const (c := (innerSL ℝ) u v)))).contDiffOn
  intro a
  by_cases hm : a ∈ U
  · exact Positive.blend (hp a hm) (hb.nonneg a) (hb.bounded a)
  have h₀ : b a = 0 := (notMem_tsupport_iff_eventuallyEq.mp (mt (@hc a) hm)).self_of_nhds
  have ht : G a = innerSL ℝ := by
    ext u v
    simp only [G,h₀,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      sub_zero,zero_mul,one_mul,zero_add]
  rw [ht]
  exact ⟨fun u v => real_inner_comm v u,fun _ ha => real_inner_self_pos.mpr ha⟩
end
end PolarHeat.Geometry
