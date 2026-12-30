/-
Smooth retraction into a prescribed neighborhood that preserves the zero section.
-/
import PolarHeat.InverseShot
import PolarHeat.ExtendSmooth


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {U : E × E → C(I,E × E)} {L : E × E → E × E} {A : E → E →L[ℝ] E}

namespace Shot

variable {P : E × E → E} {G : E × E → Form E}

theorem shrink (a : E) {r : ℝ} (hr : 0 < r) :
    ∃ f : E → E, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 a] id ∧ ∀ v, f v ∈ ball a r := by
  let b : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun v => a + b v • (v-a),contDiff_const.add
    (b.contDiff.smul (contDiff_id.sub contDiff_const)),?_,fun v => ?_⟩
  · filter_upwards [b.eventuallyEq_one] with v hv
    simp only [show b v = 1 from hv,one_smul,id_eq]
    abel
  rcases lt_or_ge (dist v a) r with hd|hd
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg b.nonneg,← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg b.le_one).trans_lt hd
  dsimp only
  rw [b.zero_of_le_dist hd,zero_smul,add_zero]
  exact mem_ball_self hr

theorem retract {Q : E × E → Prop} {R : E → Prop}
    (hq : ∀ᶠ q in 𝓝 (x,(0:E)), Q q) (hr : ∀ᶠ p in 𝓝 x, R p) :
    ∃ f : E × E → E × E, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 (x,0)] id ∧ (∀ q, Q (f q)) ∧
      ∀ p, ∃ y, R y ∧ f (p,0) = (y,0) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hq.and (continuousAt_fst.eventually hr))
  obtain ⟨u,hu,he,hs⟩ := shrink x hδ
  obtain ⟨v,hv,hf,ht⟩ := shrink 0 hδ (E := E)
  let f := fun q : E × E => (u q.1,v q.2)
  have h (q : E × E) : Q (f q) ∧ R (u q.1) :=
    hd (show f q ∈ ball (x,0) δ by rw [mem_ball,Prod.dist_eq];exact max_lt (hs q.1) (ht q.2))
  refine ⟨f,(hu.comp contDiff_fst).prodMk (hv.comp contDiff_snd),?_,fun q => (h q).1,
    fun p => ⟨u p,(h (p,0)).2,Prod.ext rfl hf.eq_of_nhds⟩⟩
  filter_upwards [continuousAt_fst.eventually he,continuousAt_snd.eventually hf] with q h₁ h₂
  exact Prod.ext h₁ h₂
end Shot
end
end PolarHeat.Geometry
