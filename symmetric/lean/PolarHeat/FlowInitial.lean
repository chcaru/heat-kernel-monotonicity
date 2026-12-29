/-
Identify both lower limits by the same approximate identity. No heat gradient enters the remainder estimate at the foot.
-/
import PolarHeat.ConeLimit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


variable [CompactSpace X]

structure Initial (P : Patch V X) : Prop where
  closed : ∀ x,P.y x = 0 → x = P.base
  unit : Tendsto (fun u => P.E.val (P.gaussian u)) (𝓝[>] 0) (𝓝 1)
  heat : ∀ t,0 < t → ContinuousAt P.Y t
  gradient : ∀ t,0 < t → ContinuousAt (fun r => (⟨fun x => ⟪P.d,P.grad r x⟫,by fun_prop⟩ : C(X,ℝ))) t

def multiplier (P : Patch V X) (r : ℝ) : C(X,ℝ) :=
  (⟨fun x => ⟪P.d,P.grad r x⟫,by fun_prop⟩ : C(X,ℝ)) + P.coords.weight * P.Y r

lemma Initial.limit (h : P.Initial) (hb : P.Bounds) (ht : 0 < t) :
    Tendsto (P.I t) (𝓝[>] 0) (𝓝 (P.I t 0)) ∧ Tendsto (P.J t) (𝓝[>] 0) (𝓝 (P.J t 0)) := by
  have hc : Tendsto (fun u => t-u) (𝓝[>] (0:ℝ)) (𝓝 t) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.sub continuous_id : Continuous (fun u => t-u)).tendsto 0) (s := Set.Ioi 0))
  have hm : ContinuousAt P.multiplier t :=
    (h.gradient _ ht).add (continuousAt_const.mul (h.heat _ ht))
  have hd : P.J t 0 = P.multiplier t P.base := by
    rw [zero_J,multiplier,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      P.correction_eq,correction,P.zero,inner_zero_left,zero_mul,zero_div,zero_mul,add_zero];rfl
  constructor
  · rw [zero_I]
    refine (moving_limit hb h.closed h.unit ((h.heat t ht).tendsto.comp hc)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (if_neg (ne_of_gt (show 0 < u from hu))).symm
  rw [hd]
  refine (moving_limit hb h.closed h.unit (hm.tendsto.comp hc)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [J,if_neg (ne_of_gt (show 0 < u from hu)),← map_add,Integral]
  congr 1
  ext x
  simp only [Function.comp_apply,multiplier,slice,Coordinates.adjust,ContinuousMap.add_apply,
    ContinuousMap.mul_apply]
  ring

end Patch
end
end PolarHeat.Face
