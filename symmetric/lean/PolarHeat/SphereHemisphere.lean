/-
Scaled tangent coordinates parametrize an open hemisphere with even coordinate functions.
-/
import PolarHeat.SphereGraphSmooth

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

namespace Frames
variable (s : Frames E F)

lemma graph_cont (x : UnitVec E) : Continuous (s.graph x) :=
  (s.smooth x).continuous.subtype_mk _

lemma graph_open (x : UnitVec E) : IsOpenMap (s.graph x) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v,hv,rfl⟩
  have hp := s.graph_pos x v
  have hc : ContinuousAt (fun y : UnitVec E => s.plane x y.val) (s.graph x v) :=
    (s.plane_smooth hp.ne').continuousAt.comp continuous_subtype_val.continuousAt
  have hh : Continuous (fun y : UnitVec E => ⟪x.val,y.val⟫) :=
    continuous_const.inner continuous_subtype_val
  have hi : s.plane x (s.graph x v).val ∈ U := by rwa [s.plane_graph]
  filter_upwards [hc.eventually (hU.mem_nhds hi),
    (hh.tendsto _).eventually (lt_mem_nhds hp)] with y hy hy'
  exact ⟨_,hy,s.graph_plane hy'⟩

def parametrization (r : ℝ) (x : UnitVec E) (v : F) := s.graph x (r⁻¹ • v)

def inverse (r : ℝ) (x : UnitVec E) (z : E) := r • s.plane x z

lemma inverse_param (hr : 0 < r) (x : UnitVec E) (v : F) :
    s.inverse r x (s.parametrization r x v).val = v := by
  rw [inverse,parametrization,s.plane_graph,smul_inv_smul₀ hr.ne']

lemma inverse_neg (r : ℝ) (x : UnitVec E) (v : E) :
    s.inverse r x (-v) = s.inverse r x v := by rw [inverse,s.plane_neg,inverse]

lemma param_open (hr : 0 < r) (x : UnitVec E) : IsOpenMap (s.parametrization r x) :=
  (s.graph_open x).comp (isOpenMap_smul₀ (inv_ne_zero hr.ne'))

lemma param_cont (r : ℝ) (x : UnitVec E) : Continuous (s.parametrization r x) :=
  (s.graph_cont x).comp (continuous_const.smul continuous_id)
end Frames
end
end PolarHeat.Round
