/-
Homotopy of special unitary loops by normalized linear interpolation of one column.
-/
import ClassicalGroups.LiftColumn

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open scoped Matrix.Norms.L2Operator ComplexConjugate unitInterval
open Matrix

variable {n : ℕ} {x y : Fin n → ℂ}

namespace Loop

def Fixed (p : Loop n) (k : ℕ) := ∀ (t : I) (i : Fin n), i.val < k → col i (p.f t) = axis i

theorem step (a : SU n) (p : Loop n) {j k : Fin n} (hk : k < j) (h : p.Fixed k)
    {v : I → Column n} (hv : Continuous v) (hs : v 0 = v 1)
    (hn : ∀ t, Off (col k (p.f t)) (v t)) (hz : ∀ t (i : Fin n), i < k → v t i = 0) :
    ∃ q : Loop n, (based a p).Homotopic (based a q) ∧ q.Fixed k ∧
      ∀ t, col k (q.f t) = normed (v t) := by
  let w (z : I × I) := route z.1 (col k (p.f z.2)) (v z.2)
  have hw : Continuous w := route_cont ((col_cont k).comp (p.cont.comp continuous_snd))
    (hv.comp continuous_snd) continuous_fst (fun z => hn z.2)
  have hf (z : I × I) : Full (w z) := normed_full ((hn z.2).along z.1)
  have hr (z : I × I) : col k (p.f z.2) + w z ≠ 0 := (hn z.2).regular z.1
  let F (z : I × I) : SU n := ⟨pass j k (p.f z.2) (w z),pass_su j k _ (hf z) (hr z)⟩
  have hc : Continuous F :=
    (pass_cont j k (p.cont.comp continuous_snd) hw hf hr).subtype_mk _
  have he (s : I) : F (s,0) = F (s,1) := by
    apply Subtype.ext
    simp only [F,w,p.same,hs]
  have h0 (t : I) : F (0,t) = p.f t := by
    apply Subtype.ext
    simp only [F,w,route_start (col_full _ _),pass_start]
  let q : Loop n := ⟨fun t => F (1,t),hc.comp (continuous_const.prodMk continuous_id),he 1⟩
  refine ⟨q,vary a p F hc h0 (fun _ => rfl) he,?_,?_⟩
  · intro t i hi
    have h' : i < k := hi
    refine pass_keep (h'.trans hk).ne h'.ne (p.f t) (h t i hi) ?_
    simp [w,route_end,normed,hz t i h']
  intro t
  exact (pass_set hk.ne _ (hf (1,t)) (hr (1,t))).trans (route_end _ _)

end Loop
end
end HeatKernel.FirstFoot.Cover
