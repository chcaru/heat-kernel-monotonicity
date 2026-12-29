/-
Reflect and recenter a pair of points without changing an invariant observable.
-/
import PolarHeat.AxisAlternative
import PolarHeat.MidpointScale

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


namespace Bridge
variable {v : V} {F : X → X → ℝ}

/-- Invariance under simultaneous changes of base point and direction. -/
def EquivariantPair (F : X → X → ℝ) : Prop :=
  ∀ e : X ≃ᵢ X, ∀ a b, F (e a) (e b) = F a b

lemma EquivariantPair.exchange (h : EquivariantPair F) (S : Symmetries X) (j : Joined X)
    (a b : X) : F a b = F b a := by
  obtain ⟨m,_,hm⟩ := half_point S j a b
  have he : F (S.flip m a) (S.flip m b) = F a b := h (S.reflection j m) _ _
  rw [← hm] at he ⊢
  rw [S.involution j m _] at he
  exact he.symm

/-- Transport a displaced observation back to the original pole. -/
lemma EquivariantPair.transport (h : EquivariantPair F) (S : Symmetries X) (j : Joined X)
    (p x q : X) : ∃ z, F p z = F p (S.flip q x) ∧
      dist z x = dist (S.flip q p) (S.flip x p) := by
  obtain ⟨m,_,hm⟩ := half_point S j x p
  have hm' : S.flip m p = x := by rw [← hm,S.involution j m _]
  have hi (u y z : X) : F (S.flip u y) (S.flip u z) = F y z := h (S.reflection j u) _ _
  refine ⟨S.flip m (S.flip x (S.flip q p)),?_,?_⟩
  · calc
      _ = F (S.flip m x) (S.flip m (S.flip x (S.flip q p))) := by rw [hm]
      _ = F (S.flip x x) (S.flip x (S.flip q p)) := by rw [hi,S.center]
      _ = F (S.flip q p) x := by rw [hi,h.exchange S j x]
      _ = F p (S.flip q x) := by rw [← hi q p (S.flip q x),S.involution j q _]
  · calc
      _ = dist (S.flip m (S.flip x (S.flip q p))) (S.flip m p) := by rw [hm']
      _ = _ := by
        rw [(S.isometry m).dist_eq]
        simpa only [S.involution j x _] using (S.isometry x).dist_eq (S.flip q p) (S.flip x p)

theorem EquivariantPair.alternative (h : EquivariantPair F) (D : RadialMetric R T)
    (hf : Free R v) (hv : D.Stable v) {ε : ℝ} (he : 0 < ε) (U : Set V) (hU : U ∈ 𝓝 v) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ y in 𝓝 (T.chart v),
      (∃ u ∈ U, dist y (T.chart u) ≤ ε * dist y (T.chart v)) ∨
      ∃ z, F T.pole z = F T.pole y ∧ dist z (T.chart v) ≤ θ * dist y (T.chart v) := by
  have hd : Tendsto (fun u : V => u+u-v) (𝓝 v) (𝓝 v) := by
    have h : Continuous (fun u : V => u+u-v) := by fun_prop
    simpa only [add_sub_cancel_right] using h.tendsto v
  obtain ⟨θ,h0,hθ,hh⟩ := D.axis_alternative hf hv he _ (hd hU)
  obtain ⟨r,hr,hq⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨θ,h0,hθ,?_⟩
  filter_upwards [Metric.ball_mem_nhds (T.chart v) hr] with y hy
  rw [mem_ball] at hy
  obtain ⟨q,hq',hy'⟩ := half_point T.S M.joining (T.chart v) y
  rw [dist_comm,dist_comm (T.chart v) y] at hq'
  rcases hq (y := q) (by linarith) with ⟨u,hu,hc⟩ | hc
  · refine Or.inl ⟨u+u-v,hu,?_⟩
    rw [← LocalFlats.reflected T.mem T.S u v]
    have h' := D.double_dist q (T.chart u) (T.chart v)
    rw [hy'] at h'
    rw [hq'] at hc
    linarith
  · obtain ⟨z,hz,hz'⟩ := h.transport T.S M.joining T.pole (T.chart v) q
    rw [hy'] at hz
    rw [hq'] at hc
    exact Or.inr ⟨z,hz,by linarith⟩

end Bridge
end
end PolarHeat
