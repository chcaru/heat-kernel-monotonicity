/-
Contraction of arbitrary special unitary loops, without any regularity hypothesis.
-/
import ClassicalGroups.ColumnHomotopy
import SmallRanks

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open scoped Matrix.Norms.L2Operator ComplexConjugate unitInterval
open Matrix

variable {n : ℕ} {x y : Fin n → ℂ}

namespace Loop

theorem advance (a : SU n) (p : Loop n) {j k : Fin n} (hk : k < j) (h : p.Fixed k) :
    ∃ q : Loop n, (based a p).Homotopic (based a q) ∧ q.Fixed (k.val+1) := by
  let x (t) := col k (p.f t)
  have hc : Continuous x := (col_cont k).comp p.cont
  have he : x 0 = x 1 := congrArg (col k) p.same
  obtain ⟨w,hw,hw',hh⟩ := last_avoids j x hc (fun t => col_full _ _) he
  let v (t) := pin j (x t) (w t)
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    by_cases hi : i = j
    · simpa [v,hi,pin_at] using hw
    simp only [v,pin,Pi.add_apply,Pi.single_eq_of_ne hi,add_zero]
    fun_prop
  have hz (t) (i : Fin n) (hi : i < k) : v t i = 0 := by
    have hr : x t i = 0 := col_orth (p.f t).property.1 (h t i hi) hi.ne
    simp [v,pin,(hi.trans hk).ne,hr]
  obtain ⟨r,hr,hr',hu⟩ := step a p hk h hv (by simp only [v,he,hw']) (fun t => (hh t).2) hz
  have hj (t) : col k (r.f t) j ≠ 0 := by
    have hv' : v t j ≠ 0 := by rw [show v t j = w t from pin_at _ _ _]; exact (hh t).1
    have hs : v t ≠ 0 := fun h => hv' (congrFun h j)
    rw [hu,normed,Pi.smul_apply]
    exact smul_ne_zero (inv_ne_zero (size_pos hs).ne') hv'
  obtain ⟨q,hq,hq',hy⟩ := step a r hk hr' (v := fun _ => axis k) continuous_const rfl
    (fun t => axis_off j k hk.ne' (hj t)) (fun _ i hi => by simp [axis,hi.ne])
  refine ⟨q,hr.trans hq,fun t i hi => ?_⟩
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with hi|hi
  · obtain rfl : i = k := Fin.ext hi
    rw [hy,normed,(axis_full i).one,inv_one,one_smul]
  exact hq' t i hi

theorem reach (a : SU n) (p : Loop n) (j : Fin n) (k : ℕ) (hk : k ≤ j.val) :
    ∃ q : Loop n, (based a p).Homotopic (based a q) ∧ q.Fixed k := by
  induction k with
  | zero => exact ⟨p,Path.Homotopic.refl _,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨r,hr,hr'⟩ := ih (by omega)
    obtain ⟨q,hq,hq'⟩ := advance a r (show (⟨k,by omega⟩ : Fin n) < j from hk) hr'
    exact ⟨q,hr.trans hq,hq'⟩

end Loop

theorem path_connected (hn : 0 < n) : PathConnectedSpace (SU n) := by
  obtain ⟨B,h⟩ := MetricHeat.coordinates_exist hn
  letI := h.atlasData
  refine ⟨⟨1⟩,fun a b => ?_⟩
  obtain ⟨f,hf,hg,hc⟩ := h.join a b
  exact ⟨⟨⟨fun t => f t.val,hc.continuous.comp continuous_subtype_val⟩,hf,hg⟩⟩

theorem simply_connected (hn : 0 < n) : SimplyConnectedSpace (SU n) := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨path_connected hn,fun a γ => ?_⟩
  let j : Fin n := ⟨n-1,by omega⟩
  obtain ⟨q,hq,hf⟩ := Loop.reach a (Loop.ofPath γ) j j.val le_rfl
  have h1 (t) : q.f t = 1 := by
    apply Subtype.ext
    apply last_column j (q.f t).property
    intro i hi
    have : i.val ≠ j.val := fun h => hi (Fin.ext h)
    exact hf t i (by unfold j at *;simp only at *;omega)
  rw [Loop.based_path,Loop.based_one _ _ h1] at hq
  exact hq
end
end HeatKernel.FirstFoot.Cover
