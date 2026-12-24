/-
A downward crossing of a lifted argument requires more alternations than the net winding.
-/
import FirstFoot.RayVariation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

def edge (i : ℤ) : ℝ := i*π

theorem edge_next (i : ℤ) : edge (i+1) = edge i + π := by simp [edge,add_mul]

theorem edge_mono : StrictMono edge :=
  fun _ _ h => mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) pi_pos

def Sector (i : ℤ) (v : ℝ) := edge i < v ∧ v < edge (i+1)

theorem sine (i : ℤ) (v : ℝ) : parity i * sin v = sin (v-edge i) := by
  rw [edge,sin_sub,sin_int_mul_pi,parity,Laurent.sign_cos]
  ring

theorem Sector.signed {i : ℤ} {v : ℝ} (hv : Sector i v) : 0 < parity i * sin v := by
  rw [sine]
  exact sin_pos_of_pos_of_lt_pi (sub_pos.mpr hv.1) (by linarith [hv.2,edge_next i])

structure Traces (a f : ℝ → ℝ) : Prop where
  cont : Continuous a
  signs : ∀ i x, Sector i (a x) → 0 < parity i*f x

variable {a f : ℝ → ℝ} {m n k j d : ℤ} {x y : ℝ}

theorem enter_above (ha : Continuous a) (hxy : x ≤ y) (hx : a x < edge j)
    (hy : edge j < a y) : ∃ z, x < z ∧ z ≤ y ∧ Sector j (a z) := by
  obtain ⟨v,hv,hw⟩ := exists_between (lt_min hy (edge_mono (show j < j+1 by omega)))
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hxy ha.continuousOn
    (show v ∈ Set.Icc (a x) (a y) from ⟨(hx.trans hv).le,(lt_min_iff.mp hw).1.le⟩)
  refine ⟨z,lt_of_le_of_ne hz.1 ?_,hz.2,he.symm ▸ hv,he.symm ▸ (lt_min_iff.mp hw).2⟩
  rintro rfl
  exact (hx.trans hv).ne he

theorem enter_below (ha : Continuous a) (hxy : x ≤ y) (hx : edge j < a x)
    (hy : a y < edge j) : ∃ z, x < z ∧ z ≤ y ∧ Sector (j-1) (a z) := by
  obtain ⟨v,hv,hw⟩ := exists_between (max_lt hy (edge_mono (show j-1 < j by omega)))
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hxy ha.continuousOn
    (show v ∈ Set.Icc (a y) (a x) from ⟨(max_lt_iff.mp hv).1.le,(hw.trans hx).le⟩)
  refine ⟨z,lt_of_le_of_ne hz.1 ?_,hz.2,he.symm ▸ (max_lt_iff.mp hv).2,?_⟩
  · rintro rfl
    exact (hw.trans hx).ne' he
  rw [sub_add_cancel,he]
  exact hw

theorem Traces.climb (h : Traces a f) (hd : ∀ i, parity (i+d) = parity i)
    (hx : Sector k (a x)) (hc : Chain f m (k+d) x)
    (hxy : x ≤ y) (hkn : k ≤ n) (hy : edge n < a y) :
    ∃ z, z ≤ y ∧ Sector n (a z) ∧ Chain f m (n+d) z := by
  suffices ∀ N : ℕ, ∀ j : ℤ, k ≤ j → j-k ≤ N → edge j < a y →
      ∃ z, z ≤ y ∧ Sector j (a z) ∧ Chain f m (j+d) z by
    exact this (n-k).toNat n hkn (by omega) hy
  intro N
  induction N with
  | zero =>
    intro j hj hn _
    rw [show j = k by omega]
    exact ⟨x,hxy,hx,hc⟩
  | succ N ih =>
    intro j hj hn h'
    rcases hj.eq_or_lt with he|he
    · rw [← he]
      exact ⟨x,hxy,hx,hc⟩
    obtain ⟨u,hu,hu',hchain⟩ := ih (j-1) (by omega) (by omega)
      ((edge_mono (show j-1 < j by omega)).trans h')
    have hw : a u < edge j := by simpa using hu'.2
    obtain ⟨v,hl,hr,hv⟩ := enter_above h.cont hu hw h'
    refine ⟨v,hr,hv,?_⟩
    have hs : 0 < parity (j+d)*f v := by rw [hd]; exact h.signs j v hv
    rw [show j-1+d = j+d-1 by omega] at hchain
    exact (show j+d-1+1=j+d by omega) ▸ hchain.append hl (by simpa using hs)

theorem Traces.straddle (h : Traces a f) {l : ℝ} (hl : Sector m (a l))
    (hlx : l ≤ x) (hx : edge j < a x) :
    ∃ z, z ≤ x ∧ j ≤ max j m ∧ Sector (max j m) (a z) ∧ Chain f m (max j m) z := by
  have hc := Chain.start (h.signs _ _ hl)
  rcases le_total j m with he|he
  · rw [max_eq_right he]
    exact ⟨l,hlx,he,hl,hc⟩
  rw [max_eq_left he]
  obtain ⟨z,hz,hw,hh⟩ := h.climb (d := 0) (fun _ => by simp) hl
    (by simpa using hc) hlx he hx
  exact ⟨z,hz,le_rfl,hw,by simpa using hh⟩

theorem Traces.directed (h : Traces a f) {l r : ℝ} (hl : Sector m (a l))
    (hr : Sector n (a r)) (limit : ∀ u i, Chain f m i u → i ≤ n)
    (hlx : l ≤ x) (hxy : x < y) (hyr : y ≤ r)
    (hx : edge j < a x) (hy : a y < edge j) : False := by
  obtain ⟨z,hz,hm,hw,hc⟩ := h.straddle hl hlx hx
  have hn := limit z _ hc
  let k := max j m
  have hh := hy.trans_le (edge_mono.monotone hm)
  obtain ⟨w,hw',hwy,hs⟩ := enter_below h.cont (hz.trans hxy.le) hw.1 hh
  have hp : 0 < parity (k+1)*f w := by
    rw [show k+1 = k-1+2 by omega,two]
    exact h.signs _ _ hs
  have he : Chain f m (k-1+2) w := by
    rw [show k-1+2=k+1 by omega]
    exact hc.append hw' hp
  obtain ⟨v,_,_,hv⟩ := h.climb two hs he (hwy.trans hyr) (by change k-1 ≤ n; unfold k; omega) hr.1
  have := limit _ _ hv
  omega

end RayCount

end
end HeatKernel.FirstFoot
