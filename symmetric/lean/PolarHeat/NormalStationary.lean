/-
A geodesic of zero initial speed is constant and the diagonal action vanishes.
-/
import PolarHeat.NormalCost

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}


variable {U : E × E → C(I,E × E)} {L : E × E → E × E}

lemma GeodesicFamily.stationary (H : GeodesicFamily g x U) :
    ∀ᶠ y in 𝓝 x, U (y,0) = ContinuousMap.const I (y,0) := by
  have hh : Tendsto (fun y => (y,(0:E))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hh.eventually H.paths,hh.eventually H.speed,
    hh.eventually H.regular] with y hp he hr
  let u := U (y,0)
  have hz (t : I) : (u t).2 = 0 := by
    have h : energy g (u t) = energy g (y,0) := he t
    simp only [energy,momentum,map_zero,zero_div] at h
    by_contra hn
    exact (half_pos ((hr t).2.pos _ hn)).ne' h
  have hd (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt (u ∘ clamp) 0 I r := by
    let t : I := ⟨r,hr⟩
    have h : HasDerivWithinAt (u ∘ clamp) (spray g (u t)) I r := hp.2 t
    rwa [show u t = ((u t).1,0) from Prod.ext rfl (hz t),spray_zero] at h
  apply ContinuousMap.ext
  intro t
  have ht := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (by simp) (show (0:ℝ) ∈ I by simp) t.property
  have hu : u t = u 0 := sub_eq_zero.mp (norm_le_zero_iff.mp
    (by simpa only [Function.comp_apply,clamp_val,show clamp 0 = 0 from clamp_val 0,
      zero_mul] using ht))
  exact hu.trans hp.1

lemma Normal.stationary (H : Normal g x U L) :
    ∀ᶠ y in 𝓝 x, L (y,y) = (y,0) ∧ cost g L (y,y) = 0 := by
  have hh : Tendsto (fun y => (y,(0:E))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [H.family.stationary,hh.eventually H.inv.left] with y hy hl
  have he : endpoints U (y,0) = (y,y) := by rw [endpoints,hy];rfl
  have hm : L (y,y) = (y,0) := he ▸ hl
  exact ⟨hm,by simp [cost,hm,energy,momentum]⟩

end
end PolarHeat.Geometry
