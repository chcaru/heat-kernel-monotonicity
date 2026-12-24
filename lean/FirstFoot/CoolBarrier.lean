/-
A maximum principle on a compact interval allows repeated maximizers.
-/
import FirstFoot.CoolBound

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

theorem barrier {ι : Type*} (I : Finset ι) (w v f : ι → ℝ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hw : ∀ i ∈ I, ContinuousOn (w i) (Set.Ici 0))
    (h0 : ∀ i ∈ I, w i 0 ≤ 0) (hend : ∀ i ∈ I, w i R ≤ 0)
    (hv : ∀ i ∈ I, ∀ t, 0 < t → HasDerivAt (w i) (v i t) t)
    (hf : ∀ i ∈ I, ∀ t, 0 < t → HasDerivAt (v i) (f i t) t)
    (hp : ∀ i ∈ I, ∀ t, 0 < t → 0 < w i t → (∀ j ∈ I, w j t ≤ w i t) → 0 < f i t) :
    ∀ i ∈ I, ∀ t ∈ Set.Icc 0 R, w i t ≤ 0 := by
  intro i hi t ht
  by_contra! h
  have hsel : ∀ j ∈ I, ∃ y ∈ Set.Icc 0 R, IsMaxOn (w j) (Set.Icc 0 R) y :=
    fun j hj => isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hR.le)
      ((hw j hj).mono Set.Icc_subset_Ici_self)
  choose! r hmem hmax using hsel
  obtain ⟨k,hk,hm⟩ := I.exists_max_image (fun j => w j (r j)) ⟨i,hi⟩
  have hg : 0 < w k (r k) := h.trans_le ((hmax i hi ht).trans (hm i hi))
  have hx : 0 < r k := lt_of_le_of_ne (hmem k hk).1 fun he => by
    rw [← he] at hg
    exact hg.not_ge (h0 k hk)
  have he : r k < R := lt_of_le_of_ne (hmem k hk).2 fun e => by
    rw [e] at hg
    exact hg.not_ge (hend k hk)
  have hh := hp k hk (r k) hx hg fun j hj =>
    (hmax j hj (hmem k hk)).trans (hm j hj)
  exact hh.not_ge (acceleration_at_max hx he (hmax k hk) (hv k hk) (hf k hk _ hx))

variable {n : ℕ} (X Y : Trajectory n)

theorem span_cont (a : ℕ × ℕ) :
    ContinuousOn (fun t => span (X.X t) (Y.X t) a) (Set.Ici 0) :=
  ((X.cont a.1).sub (Y.cont a.1)).sub ((X.cont a.2).sub (Y.cont a.2))

theorem span_d (a : ℕ × ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => span (X.X s) (Y.X s) a) (span (X.v t) (Y.v t) a) t :=
  ((X.velocity a.1 t ht).fun_sub (Y.velocity a.1 t ht)).fun_sub
    ((X.velocity a.2 t ht).fun_sub (Y.velocity a.2 t ht))

theorem span_dd (a : ℕ × ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => span (X.v s) (Y.v s) a) (span (X.F t) (Y.F t) a) t :=
  ((X.accel a.1 t ht).fun_sub (Y.accel a.1 t ht)).fun_sub
    ((X.accel a.2 t ht).fun_sub (Y.accel a.2 t ht))

end Cooling

end
end HeatKernel.FirstFoot
