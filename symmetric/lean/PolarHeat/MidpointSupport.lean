/-
Differentiate squared distance by matching upper and lower supports on two shorter segments.
-/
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


lemma touch_deriv {f g u : ℝ → ℝ} {d e : ℝ}
    (hl : ∀ s, f s ≤ u s) (hr : ∀ s, u s ≤ g s)
    (h0 : f 0 = u 0) (h1 : g 0 = u 0) (hf : HasDerivAt f d 0) (hg : HasDerivAt g e 0) :
    HasDerivAt u d 0 := by
  have hm : IsLocalMin (fun s => g s - f s) 0 := by
    refine Eventually.of_forall fun s => ?_
    simp only [h1,h0,sub_self]
    exact sub_nonneg.mpr ((hl s).trans (hr s))
  have he : e = d := sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hg.sub hf))
  subst e
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [(hasDerivAt_iff_isLittleO_nhds_zero.mp hf).def hε,
    (hasDerivAt_iff_isLittleO_nhds_zero.mp hg).def hε] with t ht hu
  simp only [Real.norm_eq_abs,h0,h1,zero_add] at *
  exact abs_le.mpr ⟨(abs_le.mp ht).1.trans
    (sub_le_sub (sub_le_sub (hl t) le_rfl) le_rfl),(sub_le_sub (sub_le_sub (hr t) le_rfl) le_rfl).trans (abs_le.mp hu).2⟩

lemma beyond (S : Symmetries X) (j : Joined X) (hb : b ∈ midpoints a x) :
    ∃ z y, y ∈ midpoints z x ∧ dist z x = dist b x ∧
      dist b y = 3/2 * dist b x := by
  obtain ⟨m,-,hm⟩ := half_point S j b x
  have hm' : S.flip m x = b := by rw [← hm,S.involution j m _]
  let z := S.flip m a
  have h₁ : dist z x = dist b x := by
    calc
      _ = dist (S.flip m a) (S.flip m b) := by rw [hm]
      _ = _ := by rw [(S.isometry m).dist_eq,hb.1,hb.2]
  have h₂ : dist b z = 2*dist b x := by
    calc
      _ = dist (S.flip m x) (S.flip m a) := by rw [hm']
      _ = _ := by rw [(S.isometry m).dist_eq,dist_comm x a,hb.2]; ring
  obtain ⟨f,hf,hz,hx⟩ := j z x
  let y := f (1/2)
  have hy : y ∈ midpoints z x := by rw [← hz,← hx]; exact segment_mid hf
  refine ⟨z,y,hy,h₁,?_⟩
  linarith [dist_triangle b x y,dist_triangle b y z,dist_comm x y,dist_comm y z,hy.1,hy.2]

lemma support_lower (b y z : X) :
    2/3 * dist b y ^ 2 - 2 * dist y z ^ 2 ≤ dist b z ^ 2 := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle b z y) 2
  rw [dist_comm z y] at h
  nlinarith [sq_nonneg (dist b z - 2*dist y z)]

lemma middle_deriv (S : Symmetries X) (j : Joined X) {c : ℝ → X}
    (hb : b ∈ midpoints a (c 0))
    (h : ∀ z m, m ∈ midpoints z (c 0) → dist z (c 0) = dist b (c 0) →
      ∃ e, HasDerivAt (fun s => dist m (c s)^2) e 0) :
    ∃ d, HasDerivAt (fun s => dist b (c s)^2) d 0 := by
  obtain ⟨z,y,hy,hz,hby⟩ := beyond S j hb
  obtain ⟨e,he⟩ := h z y hy hz
  obtain ⟨f,hf,hb',hx⟩ := j b (c 0)
  let m := f (1/2)
  have hm : m ∈ midpoints b (c 0) := by rw [← hb',← hx]; exact segment_mid hf
  obtain ⟨d,hd⟩ := h b m hm rfl
  refine ⟨_,touch_deriv (fun s => support_lower b y (c s))
    (g := fun s => 2*(dist b m^2+dist m (c s)^2)) ?_ ?_ ?_
    ((he.const_mul 2).const_sub _) ((hd.const_add _).const_mul _)⟩
  · intro s
    have h' := gap_nonneg b (c s) m
    unfold gap energy at h'
    linarith
  · rw [hby,hy.2,hz]; ring
  · rw [hm.1,hm.2]; ring

end Bridge
end
end PolarHeat
