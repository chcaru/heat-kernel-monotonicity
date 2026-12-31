/-
A nonzero fixed tangent vector would give fixed points arbitrarily close to the base point.
-/
import PolarHeat.InvolutionChart

open Filter
open scoped ContDiff Topology

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {a : E}

lemma trivial [CompleteSpace E] (h : ContDiffAt ℝ ∞ f a) (ha : f a = a)
    (hi : ∀ᶠ y in 𝓝 a, f (f y) = y) (hs : ∀ᶠ y in 𝓝 a, f y = y → y = a)
    (v : E) (hv : fderiv ℝ f a v = v) : v = 0 := by
  obtain ⟨K,hk,he⟩ := centered h ha hi
  have hm := intertwine h ha hi
  rw [← he] at hm
  have hp := hm.self_of_nhds
  rw [ha] at hp
  have ht : Tendsto (fun t : ℝ => K a + t • v) (𝓝[≠] 0) (𝓝 (K a)) := by
    simpa using (show Continuous (fun t : ℝ => K a + t • v) by fun_prop).continuousAt
      (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have hc : Tendsto (fun t : ℝ => K.symm (K a + t • v)) (𝓝[≠] 0) (𝓝 a) := by
    simpa [Function.comp_def,K.left_inv hk] using
      (K.symm.continuousAt (K.map_source hk)).tendsto.comp ht
  have hf : Tendsto f (𝓝 a) (𝓝 a) := by simpa only [ha] using h.continuousAt.tendsto
  obtain ⟨t,htn,h₁,h₂,h₃,h₄⟩ := ((show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).and
    ((ht.eventually (K.open_target.mem_nhds (K.map_source hk))).and
      ((hc.eventually hm).and ((hc.eventually hs).and
        ((hf.comp hc).eventually (K.open_source.mem_nhds hk)))))).exists
  have h₅ := h₃ (K.injOn h₄ (K.map_target h₁) (by rw [Function.comp_apply,h₂,K.right_inv h₁,map_add,map_smul,hv,← hp]))
  have hh := K.right_inv h₁
  rw [h₅] at hh
  exact (smul_eq_zero.mp (add_left_cancel (show K a + t • v = K a + 0 by simpa using hh.symm))).resolve_left htn

end IsolatedSymmetry

end
end PolarHeat.Riemann
