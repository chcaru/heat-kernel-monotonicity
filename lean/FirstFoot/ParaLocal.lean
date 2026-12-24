/-
Moving one point in a strict frame gives a local spatial maximum.
-/
import FirstFoot.ParaBest

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n : ℕ} [NeZero n] {G : ℝ → ℝ → ℝ} {s T t : ℝ} {u : Fin n → ℝ}

theorem Joint.stable (h : Joint G) (ht : 0 < t) (hf : Frame (G t) u)
    {α : Type*} {l : Filter α} {a : α → ℝ} {v : α → Fin n → ℝ}
    (ha : Tendsto a l (𝓝 t)) (hv : Tendsto v l (𝓝 u)) :
    ∀ᶠ i in l, Frame (G (a i)) (v i) := by
  have he (j : ℕ) : Tendsto (fun i => point (v i) j) l (𝓝 (point u j)) :=
    (point_continuous n j).continuousAt.tendsto.comp hv
  have hh (j : ℕ) := h.along ht ha (he j)
  unfold Frame
  rw [Finset.eventually_all]
  intro j hj
  exact ((he j).eventually_lt (he (j+1)) (hf j hj).1).and
    (((hh j).mul (hh (j+1))).eventually (gt_mem_nhds (hf j hj).2))

theorem Frame.nonzero {g : ℝ → ℝ} (hf : Frame g u) (i : Fin n) : g (u i) ≠ 0 := by
  intro he
  have hh := (hf i (mem_range.mpr i.isLt)).2
  simp [he] at hh

theorem Best.local_max (h : Best G s T t u) (hc : Joint G) (hs : 0 < s) (i : Fin n) :
    IsLocalMax (fun x => G t x ^ 2) (u i) := by
  let v (x : ℝ) := Function.update u i x
  have he : Tendsto v (𝓝 (u i)) (𝓝 u) := by
    have hc' : Continuous v := (continuous_update (A := fun _ => ℝ) i).comp
      (continuous_const (y := u) |>.prodMk continuous_id)
    simpa only [v,Function.update_eq_self] using hc'.tendsto (u i)
  filter_upwards [hc.stable (hs.trans_le h.time.1) h.frame tendsto_const_nhds he] with x hx
  by_contra! hi
  refine (h.maximum t h.time (v x) hx).not_gt (prod_lt_prod
    (fun j _ => sq_pos_of_ne_zero (h.frame.nonzero j)) ?_ ?_)
  · intro j _
    by_cases hj : j = i
    · subst j; simpa [v] using hi.le
    simp [v,Function.update_of_ne hj]
  exact ⟨i,mem_univ i,by simpa [v] using hi⟩

end Parabolic

end
end HeatKernel.FirstFoot
