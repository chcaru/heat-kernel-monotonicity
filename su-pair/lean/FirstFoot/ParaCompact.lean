/-
Weakly alternating tuples form a compact set after reducing by the period.
-/
import FirstFoot.ParaPair

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n : ℕ} [NeZero n] {G : ℝ → ℝ → ℝ} {s T t : ℝ}

def Joint (G : ℝ → ℝ → ℝ) :=
  ∀ t, 0 < t → ∀ x, ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) (t,x)

theorem Joint.along (h : Joint G) {α : Type*} {l : Filter α} {u v : α → ℝ}
    {x : ℝ} (ht : 0 < t) (hu : Tendsto u l (𝓝 t)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => G (u i) (v i)) l (𝓝 (G t x)) :=
  (h t ht x).tendsto.comp (hu.prodMk_nhds hv)

def domain (G : ℝ → ℝ → ℝ) (s T : ℝ) (n : ℕ) [NeZero n] :
    Set (ℝ × (Fin n → ℝ)) :=
  {p | p.1 ∈ Set.Icc s T ∧ p.2 ∈ Set.Icc 0 (fun _ => 4) ∧ Weak (G p.1) p.2}

theorem Joint.compact (h : Joint G) (hs : 0 < s) :
    IsCompact (domain G s T n) := by
  let box : Set (ℝ × (Fin n → ℝ)) := (Set.Icc s T) ×ˢ (Set.Icc 0 (fun _ => 4))
  have hb : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hd : domain G s T n ⊆ box := fun _ p => ⟨p.1,p.2.1⟩
  refine hb.of_isClosed_subset (isClosed_of_closure_subset ?_) hd
  intro p hp
  have hq := closure_minimal hd hb.isClosed hp
  refine ⟨hq.1,hq.2,?_⟩
  have ht := hs.trans_le hq.1.1
  let l := 𝓝[domain G s T n] p
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  have he : ∀ᶠ q in l, Weak (G q.1) q.2 :=
    by filter_upwards [self_mem_nhdsWithin] with q hq using hq.2.2
  have hu (i : ℕ) : Tendsto (fun q => point q.2 i) l (𝓝 (point p.2 i)) :=
    ((point_continuous n i).comp continuous_snd).continuousAt.continuousWithinAt
  have hv (i : ℕ) := h.along ht
    (continuous_fst.continuousAt.tendsto.mono_left (show l ≤ 𝓝 p from nhdsWithin_le_nhds)) (hu i)
  intro j hj
  exact ⟨le_of_tendsto_of_tendsto (hu j) (hu (j+1)) (he.mono fun _ e => (e j hj).1),
    le_of_tendsto ((hv j).mul (hv (j+1))) (he.mono fun _ e => (e j hj).2)⟩

end Parabolic

end
end HeatKernel.FirstFoot
