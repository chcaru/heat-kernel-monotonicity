/-
A lattice symmetry gives both the spatial reflection and its
differentiated identity, also on an affine outer wall.
-/
import PolarHeat.Mirror
import PolarHeat.CompactPeak

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Mirror

variable {w : Mirror V} {L : Submodule ℤ V} {x : V}

lemma invol (w : Mirror V) (x : V) : w.linear (w.linear x) = x :=
  Submodule.reflection_reflection ..

lemma Allowed.shift (h : w.Allowed L) : w.k • w.n ∈ L := by
  rcases h.1 with e | ⟨e, hn⟩
  · simp [e]
  · simpa [e] using L.neg_mem hn

lemma Allowed.cell (h : w.Allowed L) (hx : InCell L x) : InCell L (w.linear x) := by
  rw [cell_iff] at hx ⊢
  intro z hz
  have he := hx _ (h.2 z hz)
  rw [LinearIsometryEquiv.norm_map] at he
  have eq := w.linear.inner_map_map x (w.linear z)
  rw [invol] at eq
  rw [eq]
  exact he

lemma Allowed.outer (h : w.Allowed L) (hx : InCell L x) (hn : w.k ≠ 0) : w.Holds x := by
  obtain ⟨he, hw⟩ := h.1.resolve_left hn
  have hx' := cell_iff.mp hx _ (L.neg_mem hw)
  rw [norm_neg, inner_neg_right, real_inner_comm w.n x] at hx'
  unfold Holds cut
  rw [he]
  linarith

def Allowed.reindex (h : w.Allowed L) : L ≃ L where
  toFun z := ⟨w.linear z, h.2 _ z.2⟩
  invFun z := ⟨w.linear z, h.2 _ z.2⟩
  left_inv _ := Subtype.ext (w.invol _)
  right_inv _ := Subtype.ext (w.invol _)

lemma Allowed.theta_eq (h : w.Allowed L) (s : ℝ) (x : V) :
    theta L s (w.linear x) = theta L s x := by
  unfold theta
  rw [← h.reindex.tsum_eq]
  refine tsum_congr fun z => ?_
  change bell s (w.linear x - w.linear (z : V)) = _
  rw [← map_sub, bell, LinearIsometryEquiv.norm_map]
  rfl

lemma Allowed.flip_eq (h : w.Allowed L) (s : ℝ) (x : V) :
    theta L s (w.flip x) = theta L s x :=
  (theta_period L s (w.linear x) ⟨_,h.shift⟩).trans (h.theta_eq s x)

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

lemma Allowed.diff (h : w.Allowed L) {s : ℝ} (hs : 0 < s) (x v : V) :
    dtheta L s (w.flip x) (w.linear v) = dtheta L s x v := by
  have hd (a b : V) : HasDerivAt (fun t : ℝ => theta L s (a + t • b)) (dtheta L s a b) 0 := by
    have he : HasDerivAt (fun u : ℝ => a + u • b) b 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a)
    exact (theta_deriv L hs a).comp_hasDerivAt_of_eq 0 he (by simp)
  have eq : (fun t : ℝ => theta L s (w.flip x + t • w.linear v)) =
      fun t : ℝ => theta L s (x + t • v) := by
    funext t
    rw [← h.flip_eq s (x + t • v), flip, flip, map_add, map_smul]
    congr 1
    abel
  have he := hd (w.flip x) (w.linear v)
  rw [eq] at he
  exact he.unique (hd x v)

open Gaussian

lemma Allowed.tilted_flip (h : w.Allowed L) {s : ℝ} (hs : 0 < s) (x v : V) :
    tilted L s (w.linear v) (w.flip x) = tilted L s v x := by
  rw [tilted_eq L hs, tilted_eq L hs, h.diff hs]

lemma Allowed.tilted_tangent (h : w.Allowed L) {s : ℝ} (hs : 0 < s)
    (hx : ⟪w.n,x⟫ = w.cut) (v : V) :
    tilted L s (w.tangent v) x = tilted L s v x := by
  have he := h.diff hs x v
  rw [w.fixes _ hx] at he
  rw [tilted_eq L hs, tilted_eq L hs, w.tangent_mid, map_smul,
    map_add, he, smul_eq_mul]
  ring

end Mirror
end
end PolarHeat
