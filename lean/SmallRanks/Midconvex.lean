/-
A continuous identity on a compact interval is determined by the
endpoints if its validity is closed under taking midpoints.
-/
import SmallRanks.Basis

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

theorem fill_interval {P : ℝ → Prop} {a b : ℝ} (hc : IsClosed {r | P r})
    (ha : P a) (hb : P b)
    (hm : ∀ r s, a ≤ r → r ≤ s → s ≤ b → P r → P s → P ((r+s)/2)) :
    ∀ x ∈ Set.Icc a b, P x := by
  intro x hx
  by_contra hn
  obtain ⟨r,⟨hr,hpr⟩,hr'⟩ :=
    (isCompact_Icc.inter_right hc).exists_isMaxOn
      (show (Set.Icc a x ∩ {r | P r}).Nonempty from ⟨a,⟨le_rfl,hx.1⟩,ha⟩)
      continuousOn_id
  obtain ⟨s,⟨hs,hps⟩,hs'⟩ :=
    (isCompact_Icc.inter_right hc).exists_isMinOn
      (show (Set.Icc x b ∩ {r | P r}).Nonempty from ⟨b,⟨hx.2,le_rfl⟩,hb⟩)
      continuousOn_id
  have hne : r < x := hr.2.lt_of_ne (fun e => hn (e ▸ (show P r from hpr)))
  have hlt := hne.trans_le hs.1
  have hp := hm r s hr.1 hlt.le hs.2 hpr hps
  rcases le_total ((r+s)/2) x with h|h
  · exact (show r < (r+s)/2 by linarith).not_ge (hr'
      (show (r+s)/2 ∈ Set.Icc a x ∩ {r | P r} from ⟨⟨by linarith [hr.1],h⟩,hp⟩))
  exact (show (r+s)/2 < s by linarith).not_ge (hs'
    (show (r+s)/2 ∈ Set.Icc x b ∩ {r | P r} from ⟨⟨h,by linarith [hs.2]⟩,hp⟩))

theorem propagate {P : ℝ → Prop} {R D : ℝ} (hD : 0 < D)
    (hp : ∀ r ∈ Set.Icc 0 D, P r)
    (he : ∀ s, D < s → s ≤ R → P (s-D) → P (s-D/2) → P s) :
    ∀ r ∈ Set.Icc 0 R, P r := by
  have step (k : ℕ) : ∀ r ∈ Set.Icc 0 R, r ≤ D + k*(D/2) → P r := by
    induction k with
    | zero =>
      intro r hr h
      exact hp _ ⟨hr.1,by simpa using h⟩
    | succ k ih =>
      intro r hr h
      rw [Nat.cast_succ] at h
      rcases le_or_gt r D with hd|hd
      · exact hp r ⟨hr.1,hd⟩
      exact he r hd hr.2 (ih _ ⟨by linarith,by linarith [hr.2]⟩ (by linarith))
        (ih _ ⟨by linarith,by linarith [hr.2]⟩ (by linarith))
  obtain ⟨k,hk⟩ := exists_nat_gt (R/(D/2))
  have hh := (div_lt_iff₀ (half_pos hD)).mp hk
  exact fun r hr => step k r hr (by linarith [hr.2])

end
end HeatKernel.FirstFoot.SmallRanks
