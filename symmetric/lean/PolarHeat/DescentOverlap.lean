/-
Chart transitions are smooth through one fixed deck transformation on a neighborhood.
-/
import PolarHeat.DescentAtlas

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {Y : Type} [MetricSpace Y] {p : X → Y} {v w : T} {y : Y}
open Set Metric Riemann

namespace Descent
variable {q} (c : q.Descent p)
open Bundle Manifold
open scoped Manifold
variable [CompactSpace X]

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {u : T} {g : B → X} {t : B}

omit [CompactSpace X] [NormedSpace ℝ B] in
lemma lifts (hs : p (g t) ∈ (c.sheet u).source) (hg : ContinuousAt g t) :
    ∃ U ∈ M.G, ∀ᶠ v in 𝓝 t, c.sheet u (p (g v)) = q.move U (g v) := by
  let z := c.sheet u (p (g t))
  have hz : p z = p (g t) := by
    simpa only [c.sheet_back] using (c.sheet u).left_inv hs
  obtain ⟨U,hU,he,hp⟩ := c.deck (g t) z hz.symm
  have ht : q.move U (g t) ∈ (c.sheet u).target := he ▸ (c.sheet u).map_source hs
  refine ⟨U,hU,?_⟩
  filter_upwards [((q.move U).continuous.continuousAt.comp hg).eventually
    ((c.sheet u).open_target.mem_nhds ht)] with v hv
  have h := (c.sheet u).right_inv hv
  simpa only [Function.comp_apply,c.sheet_back,hp] using h

theorem patch_at (hs : p (g t) ∈ (c.patch u).source) (hg : ContinuousAt g t)
    (hb : ContDiffAt ℝ ∞ (fun v => q.b (g v)) t) :
    ContDiffAt ℝ ∞ (c.patch u ∘ p ∘ g) t := by
  obtain ⟨U,hU,he⟩ := c.lifts (u := u) hs.1 hg
  let V := star (M.travel u) * U
  have hV := M.mul (M.inv (M.travel_mem u)) hU
  have hj (x : X) : (q.move (M.travel u)).symm (q.move U x) = q.move V x := by
    rw [show V = _ from rfl,q.mul (M.inv (M.travel_mem u)) hU]
    have h := q.inverse (M.travel_mem u) ((q.move (M.travel u)).symm (q.move U x))
    rw [IsometryEquiv.apply_symm_apply] at h
    exact h.symm
  have hx : dist ((q.move (M.travel u)).symm (c.sheet u (p (g t)))) q.o < c.d.r := hs.2.2
  rw [he.self_of_nhds,hj] at hx
  have ht := c.d.smooth_at _ hx
  rw [q.action hV] at ht
  refine (ht.comp t (V.contDiff.contDiffAt.comp t hb)).congr_of_eventuallyEq ?_
  filter_upwards [he] with v hv
  change c.d.L (q.b ((q.move (M.travel u)).symm (c.sheet u (p (g v))))) = c.d.L (V (q.b (g v)))
  rw [hv,hj,q.action hV]

end Descent
end Orbit
end SymmetricPair
end
end PolarHeat
