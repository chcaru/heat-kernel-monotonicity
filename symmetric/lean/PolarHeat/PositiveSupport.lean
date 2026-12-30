/-
A positive dominant root uses every simple root of the connected system.
-/
import PolarHeat.BaseConnected
import PolarHeat.DominantUnique

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

lemma simple (ha : a ∈ base R q) : a ∈ cone R q := Submodule.subset_span ha

variable [Fintype ι]

lemma positive (hx : x ∈ pos R q) : x ∈ cone R q :=
  generate (P := (· ∈ cone R q)) (fun _ => simple)
    (fun _ _ => (cone R q).add_mem) hx

omit [Fintype ι] in
lemma summand (hx : x ∈ cone R q) (hp : 0 < ⟪u,x⟫) :
    ∃ a ∈ base R q, 0 < ⟪u,a⟫ ∧ x-a ∈ cone R q := by
  induction hx using Submodule.span_induction with
  | zero => simp at hp
  | mem v hv => exact ⟨v,hv,hp,by simp⟩
  | add v w hv hw ih jh =>
    rw [inner_add_right] at hp
    by_cases h : 0 < ⟪u,v⟫
    · obtain ⟨a,ha,he,hm⟩ := ih h
      exact ⟨a,ha,he,by rw [add_sub_right_comm];exact (cone R q).add_mem hm hw⟩
    obtain ⟨a,ha,he,hm⟩ := jh (by linarith)
    exact ⟨a,ha,he,by rw [add_sub_assoc];exact (cone R q).add_mem hv hm⟩
  | smul n v hv ih =>
    cases n with
    | zero => simp at hp
    | succ n =>
      rw [← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right] at hp
      obtain ⟨a,ha,he,hm⟩ := ih (pos_of_mul_pos_right hp (by positivity))
      exact ⟨a,ha,he,by rw [succ_nsmul,add_sub_assoc]; exact (cone R q).add_mem ((cone R q).smul_mem _ hv) hm⟩

theorem support (f : Dynkin.Frame R q) (hx : x ∈ pos R q)
    (hd : Dominant R q x) (ha : a ∈ base R q) : x-a ∈ cone R q := by
  obtain ⟨b,hb,_,hm⟩ := summand (positive hx) (real_inner_self_pos.mpr (f.ne hx.1))
  refine f.connected (fun v => x-v ∈ cone R q) ⟨b,hb,hm⟩ ?_ ha
  intro b hb hm a ha hn
  by_cases e : b = a
  · exact e ▸ hm
  have hp : 0 < ⟪a,x-b⟫ := by
    rw [inner_sub_right,real_inner_comm x a,real_inner_comm b a]
    exact sub_pos.mpr ((lt_of_le_of_ne (f.obtuse hb ha e) hn).trans_le (hd _ ha.1))
  obtain ⟨v,hv,he,hl⟩ := summand hm hp
  have h : a = v := Classical.byContradiction fun h => he.not_ge (f.obtuse ha hv h)
  subst v
  rw [sub_right_comm] at hl
  simpa using (cone R q).add_mem hl (simple hb)

theorem acute (f : Dynkin.Frame R q) (hx : x ∈ pos R q) (hy : y ∈ pos R q)
    (dx : Dominant R q x) (dy : Dominant R q y) : 0 < ⟪x,y⟫ := by
  obtain ⟨b,hb,hp,_⟩ := summand (positive hx) (real_inner_self_pos.mpr (f.ne hx.1))
  exact hp.trans_le (sub_nonneg.mp (by rw [← inner_sub_right]; exact dx.nonneg (support f hy dy hb)))

end Alcove

end
end PolarHeat.Harmonic
