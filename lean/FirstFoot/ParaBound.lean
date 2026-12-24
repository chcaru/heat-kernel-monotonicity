/-
A single exponential factor works on each compact positive time interval.
-/
import FirstFoot.ParaGain

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n m σ τ : ℕ} {s T : ℝ} {f : Heat n} {g : Heat m}

def Clear (g : Heat m) := ∀ t, 0 < t → ∀ x, g.eval t x ≠ 0

theorem penalty_joint (hg : Columns g τ) (hz : Clear g) (n : ℕ) :
    Joint (penalty n g) := by
  intro t ht v
  have hu : Tendsto Prod.fst (𝓝 (t,v)) (𝓝 t) := continuous_fst.tendsto _
  have hv : Tendsto Prod.snd (𝓝 (t,v)) (𝓝 v) := continuous_snd.tendsto _
  have hh := hu.mul hv
  have hq := (joint_eval hg).along ht hu hh
  have hb := (joint_slope hg).along ht hu hh
  have hc := (joint_curve hg).along ht hu hh
  have hd := (joint_time hg).along ht hu hh
  unfold penalty loss
  exact Tendsto.add (Tendsto.add
    (tendsto_const_nhds.div (hu.const_mul 2) (by positivity))
    (((hv.pow 2).const_mul _).div_const _))
      (((hc.sub hd).sub ((hv.const_mul _).mul hb)).div hq (hz t ht _))

theorem bound (hg : Columns g τ) (hz : Clear g) (hs : 0 < s) (ht : s ≤ T) (n : ℕ) :
    ∃ K, ∀ t, t ∈ Set.Icc s T → ∀ v, v ∈ Set.Icc (0:ℝ) 4 → penalty n g t v < K := by
  let S := Set.Icc s T ×ˢ Set.Icc (0:ℝ) 4
  have hc : ContinuousOn (fun p => penalty n g p.1 p.2) S := fun p hp =>
    (penalty_joint hg hz n _ (hs.trans_le hp.1.1) _).continuousWithinAt
  obtain ⟨p,_,hh⟩ := (show IsCompact S from isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(s,0),⟨le_rfl,ht⟩,le_rfl,by norm_num⟩ hc
  exact ⟨penalty n g p.1 p.2+1,fun t ht v hv =>
    lt_of_le_of_lt (hh (show (t,v) ∈ S from ⟨ht,hv⟩)) (lt_add_one _)⟩

theorem survives [NeZero n] (hf : Columns f σ) (hg : Columns g τ) (hz : Clear g)
    (he : Jets.Bilinear 1 f.wr g.wr) (hs : 0 < s) (ht : s ≤ T)
    (ha : Alternates n s (f.eval s)) : Alternates n T (f.eval T) := by
  obtain ⟨K,hK⟩ := bound hg hz hs ht n
  have hh : Grows (gauge f K) s T := fun t ht v hv =>
    grow he (hs.trans_le ht.1) (hz t (hs.trans_le ht.1) _) (hK t ht v hv)
  exact (gauge_frame (hs.trans_le ht) K).mpr (propagate (gauge_joint hf K)
    (gauge_paired hf K) hs ht hh ((gauge_frame hs K).mp ha))

end Parabolic

end
end HeatKernel.FirstFoot
