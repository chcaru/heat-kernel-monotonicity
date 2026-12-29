/-
The geometric reason for infinitely many midpoints: a path of
isometries in the endpoint stabilizer moves one minimizing arc.
The proof needs the rotation of only one root.
-/
import PolarHeat.MetricTransfer
import PolarHeat.SheetGeometry
import PolarHeat.Hinged
import PolarHeat.Mirror

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type*} [MetricSpace X] {L : Submodule ℤ V} {f : V → X} {a : X}

open Bridge

structure Rotation (f : V → X) (ξ : V) (a : X) : Prop where
  orbit : ∃ g : ℝ → X → X,
    (∀ x, Continuous (fun t => g t x)) ∧ (∀ t, Isometry (g t)) ∧
    (∀ x, g 0 x = x) ∧ (∀ t, g t a = a) ∧
    (∀ t x, ⟪ξ,x⟫ = ‖ξ‖ ^ 2 → g t (f x) = f x) ∧
    (∀ x, g 1 (f x) = f ((Mirror.mk ξ 0).linear x))

omit [InnerProductSpace ℝ V] in
lemma many_mids {b m : X} (hm : m ∈ midpoints a b) {g : ℝ → X → X}
    (hc : Continuous (fun t => g t m)) (hi : ∀ t, Isometry (g t))
    (h0 : g 0 m = m) (ha : ∀ t, g t a = a) (hb : ∀ t, g t b = b)
    (h1 : g 1 m ≠ m) : (midpoints a b).Infinite := by
  refine Set.Infinite.of_image (dist m) ?_
  let d (t : ℝ) := dist m (g t m)
  have hd : Continuous d := continuous_const.dist hc
  have ht : d 0 < d 1 := by
    simp only [d,h0,dist_self]
    exact dist_pos.mpr h1.symm
  refine (Set.Icc_infinite ht).mono ?_
  intro r hr
  obtain ⟨s,-,e⟩ := intermediate_value_Icc zero_le_one hd.continuousOn hr
  refine ⟨g s m,⟨?_,?_⟩,e⟩
  · simpa [ha] using ((hi s).dist_eq a m).trans hm.1
  simpa [hb] using ((hi s).dist_eq m b).trans hm.2

namespace LocalFlats

variable {M : LocalFlats X L} {x ξ : V}

def CompleteChart (M : LocalFlats X L) (f : V → X) : Prop :=
  ∀ x, (fun v => f (x+v)) ∈ M.charts (f x)

lemma CompleteChart.period_of_eq (h : M.CompleteChart f) (x y : V)
    (he : f x = f y) : y-x ∈ L := by
  obtain ⟨w,hw,hd⟩ := M.nearest (h x) (y-x)
  simp only [add_sub_cancel, he, dist_self, eq_comm (a := (0 : ℝ)), norm_eq_zero, sub_eq_zero] at hd
  exact hd.symm ▸ hw.1

lemma conjugate (hf : f ∈ M.charts a) (h : M.CompleteChart f) (hx : InCell L x)
    (hr : Rotation f ξ a) (hξ : ξ ≠ 0) (he : ⟪ξ,x⟫ = ‖ξ‖ ^ 2) :
    (midpoints a (f x)).Infinite := by
  obtain ⟨g,hc,hi,h0,ha,hb,h1⟩ := hr.orbit
  have hm : f ((1/2 : ℝ) • x) ∈ midpoints a (f x) := by
    simpa only [zero_smul,one_smul,M.center _ _ hf] using segment_mid (M.segment hf hx)
  refine many_mids hm (hc _) hi (h0 _) ha (fun t => hb t x he) ?_
  rw [h1,Mirror.linear_eq]
  have hl : 2 * ⟪ξ,(1/2 : ℝ) • x⟫ / ‖ξ‖ ^ 2 = 1 := by
    rw [real_inner_smul_right,he]
    field_simp [norm_ne_zero_iff.mpr hξ]
  simp only [hl,one_smul]
  intro h'
  have hper := h.period_of_eq _ _ h'
  rw [sub_sub_cancel] at hper
  have hh := cell_iff.mp hx ξ hper
  rw [real_inner_comm ξ x,he] at hh
  linarith [pow_pos (norm_pos_iff.mpr hξ) 2]

end LocalFlats
end
end PolarHeat
