/-
Sign information for the amplitude and the radial Hessian.
-/
import ClassicalGroups.BranchLaw

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {S : Finset (Fin n)} {F : Family n}

namespace Law

theorem side (L : Law F S) :
    ∀ᶠ s in 𝓝 0, (s < 0 → (balanced S = false → L.r s < 0) ∧
      (balanced S = true → 0 < L.r s)) ∧ (0 < s → balanced S = false → 0 < L.r s) := by
  filter_upwards [L.amplitude] with s hs
  rw [hs.1]
  cases balanced S
  · simp only [target,Bool.false_eq_true,if_false,forall_true_left,IsEmpty.forall_iff,and_true]
    exact ⟨fun h => mul_neg_of_neg_of_pos h hs.2,fun h => mul_pos h hs.2⟩
  simp only [target,if_true,Bool.true_eq_false,forall_true_left,IsEmpty.forall_iff,true_and]
  exact ⟨fun h => mul_pos (sqrt_pos_of_pos (neg_pos.mpr h)) hs.2,fun _ => trivial⟩

theorem approaches (L : Law F S) :
    Tendsto (fun s => atBlock S s (L.r s)) (𝓝 0) (𝓝 0) := by
  simpa only [Function.comp_def,id_eq,block_zero,origin_zero] using
    ((block_smooth S).continuous.tendsto (0,0)).comp (tendsto_id.prodMk_nhds L.vanishes)

end Law

theorem radial_sign (h : Turning F) (hc : Cut S i j) (hs : 2*S.card ≤ n) :
    ∀ᶠ p : Plane in 𝓝 0, F.Critical (path S p) → p.2 ≠ 0 →
      Model.sign (balanced S) p.2 (D (step S) (F.A i j) (path S p)) := by
  let M := h.model hc hs
  filter_upwards [M.good] with p hp
  intro hz hn
  obtain ⟨s,r⟩ := p
  have he := ((F.critical_block hc s r).mp hz).resolve_left hn
  have hh := hp.2.2.2.2.2 he hn
  simp only at hh
  rw [(Model.derivative (diff (slice_smooth F S i j) (s,r))).deriv,slice_R] at hh
  exact hh

theorem radial_value (F : Family n) (hc : Cut S i j) (hz : F.Critical (atBlock S s r))
    (hr : r ≠ 0) :
    D (step S) (D (step S) F.val) (atBlock S s r) =
      q n S.card * (r*D (step S) (F.A i j) (atBlock S s r)) := by
  have he : (fun x => D (step S) F.val (atBlock S s x)) =
      fun x => q n S.card * (x * F.A i j (atBlock S s x)) := by
    funext x
    exact (d_line (diff F.smooth) (origin n s) (step S) x).unique (F.block_derivative hc s x)
  have hd : HasDerivAt (fun x => F.A i j (atBlock S s x))
      (D (step S) (F.A i j) (atBlock S s r)) r := d_line (diff (F.A_smooth _ _)) _ _ _
  have ha : HasDerivAt (fun x => D (step S) F.val (atBlock S s x))
      (D (step S) (D (step S) F.val) (atBlock S s r)) r :=
    d_line (diff (smooth_D F.smooth _)) _ _ _
  rw [he] at ha
  have hb := ha.unique (((hasDerivAt_id' r).mul hd).const_mul (q n S.card))
  rw [((F.critical_block hc s r).mp hz).resolve_left hr,mul_zero,zero_add] at hb
  exact hb
end
end HeatKernel.FirstFoot.Branches
