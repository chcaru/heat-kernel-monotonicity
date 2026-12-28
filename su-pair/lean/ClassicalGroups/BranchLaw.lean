/-
The nonzero critical amplitude is unique after orienting equal blocks.
-/
import ClassicalGroups.AmplitudeLimit

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {S : Finset (Fin n)} {F : Family n}

def balanced (S : Finset (Fin n)) := decide (2*S.card = n)

def Small (S : Finset (Fin n)) := 0 < S.card ∧ 2*S.card ≤ n

theorem Small.cut (h : Small S) : ∃ i j, Cut S i j := by
  obtain ⟨i,hi⟩ := card_pos.mp h.1
  obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by
    by_contra! he
    have hh := card_le_card (s := univ) (t := S) (fun i _ => he i)
    rw [card_univ,Fintype.card_fin] at hh
    unfold Small at h
    omega
  exact ⟨i,j,hi,hj⟩

structure Law (F : Family n) (S : Finset (Fin n)) where
  small : Small S
  δ : ℝ
  pos : 0 < δ
  r : ℝ → ℝ
  factor : ℝ → ℝ
  lead : ℝ
  lead_pos : 0 < lead
  tends : Tendsto factor (𝓝 0) (𝓝 lead)
  vanishes : Tendsto r (𝓝 0) (𝓝 0)
  amplitude : ∀ᶠ s in 𝓝 0, r s = target (balanced S) s * factor s ∧ 0 < factor s
  roots : ∀ᶠ s in 𝓝 0, ∀ x, |x| ≤ δ →
    ((oriented (balanced S) x ∧ F.Critical (atBlock S s x)) ↔
      (active (balanced S) s ∧ x = r s))

theorem law_exists (h : Turning F) (hc : Small S) : Nonempty (Law F S) := by
  obtain ⟨i,j,hij⟩ := hc.cut
  let M := h.model hij hc.2
  obtain ⟨δ,hδ⟩ := M.strip
  refine ⟨hc,δ,hδ.pos,Model.Strip.solve M δ,Model.Strip.stretch M δ,(M.v 0)⁻¹,
    inv_pos.mpr M.hv,hδ.stretch_limit,hδ.vanishes,hδ.solution_eq,?_⟩
  filter_upwards [hδ.roots] with s hs
  intro x hx
  refine Iff.trans ?_ (hs x hx)
  refine and_congr_right fun ho => ?_
  rw [F.critical_block hij,or_iff_right ho.1]
  rfl

namespace Law

variable (L : Law F S)

theorem critical (L : Law F S) :
    ∀ᶠ s in 𝓝 0, active (balanced S) s →
      oriented (balanced S) (L.r s) ∧ F.Critical (atBlock S s (L.r s)) := by
  filter_upwards [L.roots,Metric.tendsto_nhds.mp L.vanishes _ L.pos] with s hs he
  rw [Real.dist_eq,sub_zero] at he
  exact fun ha => (hs _ he.le).mpr ⟨ha,rfl⟩

theorem zero (L : Law F S) : L.r 0 = 0 := by
  rw [L.amplitude.self_of_nhds.1]
  cases balanced S <;> simp [target]

end Law
end
end HeatKernel.FirstFoot.Branches
