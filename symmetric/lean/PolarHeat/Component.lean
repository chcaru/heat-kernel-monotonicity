/-
Closure of a pair of adjacent roots and its completions.
Any other root is orthogonal to the entire block they generate.
-/
import PolarHeat.Blocks

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L S : Submodule ℤ V} {r : ℝ} {x y z : V}

lemma Minimum.signed (m : Minimum L r) (T : TriangleLaw L)
    (hx : x ∈ Roots L r) (hz : z ∈ Roots L r) (hxS : x ∈ S) (h : z ∉ S)
    (hn : ⟪x, z⟫ ≠ 0) : ⟪x, z⟫ = r ∨ ⟪x, -z⟫ = r := by
  rcases m.inner_cases T hx hz with e | e | e | e | e
  · exact (h (e ▸ hxS)).elim
  · exact (h (by simpa [e] using S.neg_mem hxS)).elim
  · exact .inl e
  · exact .inr (by rw [inner_neg_right, e, neg_neg])
  · exact (hn e).elim

private lemma touches (m : Minimum L r) (T : TriangleLaw L) (hx : x ∈ Roots L r)
    (hy : y ∈ Roots L r) (hz : z ∈ Roots L r) (he : ⟪x, y⟫ = r)
    (hxS : x ∈ S) (hyS : y ∈ S)
    (hE : ∀ w ∈ Roots L r, ⟪x, w⟫ = r → ⟪y, w⟫ = r → w ∈ S)
    (he' : ⟪x, z⟫ = r) : z ∈ S := by
  have hd := roots_diff hx hz he'
  have hb : ⟪y, x⟫ = r := by rw [real_inner_comm]; exact he
  have ha : ⟪x, x - z⟫ = r := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hx.2, he']
    ring
  rcases m.inner_cases T hy hz with e | e | e | e | e
  · exact e ▸ hyS
  · simpa [e] using S.neg_mem hyS
  · exact hE z hz he' e
  · have h : y = x - z := by
      by_contra hn
      have hle := m.upper hy hd hn
      rw [inner_sub_right, hb, e] at hle
      linarith [m.pos]
    simpa [h] using S.sub_mem hxS hyS
  · have hm := hE _ hd ha (by rw [inner_sub_right, hb, e, sub_zero])
    simpa using S.sub_mem hxS hm

private lemma pair_ortho (m : Minimum L r) (T : TriangleLaw L) (hx : x ∈ Roots L r)
    (hy : y ∈ Roots L r) (hz : z ∈ Roots L r) (he : ⟪x, y⟫ = r)
    (hxS : x ∈ S) (hyS : y ∈ S)
    (hE : ∀ w ∈ Roots L r, ⟪x, w⟫ = r → ⟪y, w⟫ = r → w ∈ S)
    (h : z ∉ S) : ⟪x, z⟫ = 0 := by
  by_contra hn
  rcases m.signed T hx hz hxS h hn with e | e
  · exact h (touches m T hx hy hz he hxS hyS hE e)
  · exact h (by simpa using S.neg_mem (touches m T hx hy (roots_neg hz) he hxS hyS hE e))


private lemma leaf (m : Minimum L r) (T : TriangleLaw L) (hz : z ∈ Roots L r)
    (hE : ∀ w ∈ Roots L r, ⟪x, w⟫ = r → ⟪y, w⟫ = r → w ∈ S)
    (h : z ∉ S) (ex : ⟪x, z⟫ = 0) (ey : ⟪y, z⟫ = 0)
    (w : V) (hw : w ∈ Roots L r) (aw : ⟪x, w⟫ = r) (bw : ⟪y, w⟫ = r) :
    ⟪w, z⟫ = 0 := by
  have hwS := hE w hw aw bw
  by_contra hn
  rcases m.signed T hw hz hwS h hn with e | e
  · have F := hE _ (roots_diff hw hz e)
      (by rw [inner_sub_right, aw, ex, sub_zero]) (by rw [inner_sub_right, bw, ey, sub_zero])
    exact h (by simpa using S.sub_mem hwS F)
  · have F := hE _ (roots_diff hw (roots_neg hz) e)
      (by rw [inner_sub_right, inner_neg_right, aw, ex, neg_zero, sub_zero])
      (by rw [inner_sub_right, inner_neg_right, bw, ey, neg_zero, sub_zero])
    exact h (by simpa using S.sub_mem F hwS)

/-- Isolate one integral orthogonal factor inside the shortest shell span. -/
lemma Balanced.component [FiniteDimensional ℝ V] [DiscreteTopology L]
    (B : Balanced L) (m : Minimum L r) :
    ∃ S, Block S ∧ S ≠ ⊥ ∧ S ≤ Submodule.span ℤ (Roots L r) ∧
      ∀ z ∈ Roots L r, z ∉ S → ∀ u ∈ S, ⟪u, z⟫ = 0 := by
  classical
  obtain ⟨x, hx⟩ := m.attained
  by_cases h : ∃ y ∈ Roots L r, ⟪x, y⟫ = r
  · obtain ⟨y, hy, he⟩ := h
    obtain ⟨E, hE⟩ := ext_finset m {x, y}
    let A := insert x (insert y (E : Set V))
    let S := Submodule.span ℤ A
    have hxS : x ∈ S := Submodule.subset_span (by simp [A])
    have hyS : y ∈ S := Submodule.subset_span (by simp [A])
    have hall (w) (hw : w ∈ Roots L r) (aw : ⟪x, w⟫ = r) (bw : ⟪y, w⟫ = r) : w ∈ S :=
      Submodule.subset_span (by
        have hem : w ∈ E := (hE w).mpr ⟨hw, by simp [aw, bw]⟩
        simp [A, hem])
    have hsub : A ⊆ Roots L r := by
      intro z hz
      rcases hz with rfl | rfl | hz
      · exact hx
      · exact hy
      · exact ((hE _).mp hz).1
    refine ⟨S, B.pair_block m hx hy he hE, ?_, Submodule.span_mono hsub, ?_⟩
    · exact fun e => m.ne hx (by simpa [e] using hxS)
    · intro z hz hn u hu
      have ex := pair_ortho m B.triangle hx hy hz he hxS hyS hall hn
      have ey := pair_ortho m B.triangle hy hx hz (by rw [real_inner_comm]; exact he) hyS hxS
        (fun w hw bw aw => hall w hw aw bw) hn
      refine span_ortho (A := A) ?_ hu
      intro w hw
      rcases hw with rfl | rfl | hw
      · exact ex
      · exact ey
      · have ew := (hE w).mp hw
        exact leaf m B.triangle hz hall hn ex ey w ew.1 (ew.2 x (by simp)) (ew.2 y (by simp))
  · let S := Submodule.span ℤ ({x} : Set V)
    have hxS : x ∈ S := Submodule.subset_span (by simp)
    refine ⟨S, Block.line x (m.ne hx), ?_, Submodule.span_mono (Set.singleton_subset_iff.mpr hx),
      fun z hz hn u hu => span_ortho ?_ hu⟩
    · exact fun e => m.ne hx (by simpa [e] using hxS)
    · intro v hv
      rw [Set.mem_singleton_iff.mp hv]
      by_contra he
      rcases m.signed B.triangle hx hz hxS hn he with e | e
      · exact h ⟨z, hz, e⟩
      · exact h ⟨-z, roots_neg hz, e⟩
end
end PolarHeat
