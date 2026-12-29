/-
One attachment per external node and no endpoint attachments on a longest chain.
-/
import PolarHeat.PeriodChain

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ADE
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {S : Set V} {x y z v w q : V} {L : Submodule ℤ V}
    {i j k n : ℕ} {p : ℕ → V}


structure Hook (p : ℕ → V) (n k : ℕ) (x : V) (r : ℝ) : Prop where
  at_node : k < n
  edge : ⟪x,step p k⟫ = -r
  drop : ∀ i ≤ k, ∀ j ≤ n, k < j → ⟪x,p j - p i⟫ = -r
  other : ∀ i < n, i ≠ k → ⟪x,step p i⟫ = 0

lemma Base.nonpos (b : Base S L r q) (hx : x ∈ S) (hy : y ∈ S) (he : x ≠ y) :
    ⟪x,y⟫ ≤ 0 := by
  rcases b.obtuse _ hx _ hy he with h|h <;> linarith [b.minimum.pos]

namespace Chain
variable (c : Chain S r p n) (b : Base S L r q)
include c b

lemma increasing (hi : i < j) (hj : j ≤ n) : ⟪p i,q⟫ < ⟪p j,q⟫ := by
  induction j,hi using Nat.le_induction with
  | base =>
    have h := b.positive _ (c.mem i hj)
    rwa [step,inner_sub_left,sub_pos] at h
  | succ j _ ih =>
    have h := b.positive _ (c.mem j hj)
    rw [step,inner_sub_left,sub_pos] at h
    exact (ih (by omega)).trans h

lemma falling (hx : x ∈ S) (ho : x ∉ nodes p n) (hi : i ≤ j) (hj : j ≤ n) :
    ⟪x,p j⟫ ≤ ⟪x,p i⟫ := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h := b.nonpos hx (c.mem j hj) (fun e => ho ⟨j,hj,e.symm⟩)
    rw [step,inner_sub_right,sub_nonpos] at h
    exact h.trans (ih (by omega))

lemma hook (hx : x ∈ S) (ho : x ∉ nodes p n) (hk : k < n) (he : ⟪x,step p k⟫ ≠ 0) :
    Hook p n k x r := by
  have e := (b.obtuse _ hx _ (c.mem k hk) (fun e => ho ⟨k,hk,e.symm⟩)).resolve_right he
  have ha : x + (p n-p 0) ∈ L := by
    suffices p n-p 0 ∈ L from L.add_mem (b.roots hx).1 this
    generalize ht : n = m
    have hu : m ≤ n := by omega
    clear ht
    induction m with
    | zero => simp
    | succ j ih =>
      simpa only [step,sub_add_sub_cancel] using
        L.add_mem (b.roots (c.mem j hu)).1 (ih (by omega))
  have h₀ : x + (p n-p 0) ≠ 0 := by
    intro h
    have hh := congrArg (fun z => ⟪z,q⟫) h
    simp only [inner_add_left,inner_sub_left,inner_zero_left] at hh
    linarith [b.positive _ hx,c.increasing b c.length le_rfl]
  have h := b.minimum.lower _ ha h₀
  rw [norm_add_sq_real,(b.roots hx).2,c.side n le_rfl 0 (by omega) (by omega),
    inner_sub_right] at h
  have f := fun {i j : ℕ} => @falling V _ _ r S x q L i j n p c b hx ho
  refine ⟨hk,e,?_,?_⟩
  · intro i hi j hj hj'
    rw [inner_sub_right]
    rw [step,inner_sub_right] at e
    linarith [f hi hk.le,f hj' hj,f (Nat.zero_le i) (hi.trans hk.le),f hj le_rfl]
  intro i hi hn
  rw [step,inner_sub_right] at e ⊢
  rcases hn.lt_or_gt with h'|h'
  · linarith [f h' hk.le,f (Nat.zero_le i) hi.le,f hk le_rfl,f (Nat.le_succ i) hi]
  linarith [f h' hi.le,f (Nat.zero_le k) hk.le,f hi le_rfl,f (Nat.le_succ i) hi]

omit b in
lemma append (hx : x ∈ S) (hs : ‖x‖^2 = 2*r)
    (hh : ∀ i < n, ⟪x,p n - p i⟫ = -r) : ∃ p, Chain S r p (n+1) := by
  let a := fun i => if i ≤ n then p i else x + p n
  have h (i) (hi : i ≤ n) : a i = p i := if_pos hi
  have e : a (n+1) = x + p n := if_neg (by omega)
  have d (i) (hi : i ≤ n) : ‖a (n+1) - a i‖^2 = 2*r := by
    rw [e,h i hi]
    rcases hi.eq_or_lt with rfl|hi
    · simpa
    rw [add_sub_assoc,norm_add_sq_real,hs,hh _ hi,c.side _ le_rfl _ hi.le hi.ne']
    ring
  refine ⟨a,by omega,?_,?_⟩
  · intro i hi
    rcases (show i ≤ n by omega).eq_or_lt with rfl|hi
    · simpa [step,e,h _ le_rfl]
    rw [step,h _ hi,h _ hi.le]
    exact c.mem _ hi
  intro i hi j hj hn
  rcases hi.eq_or_lt with rfl|hi
  · exact d _ (by omega)
  rcases hj.eq_or_lt with rfl|hj
  · rw [norm_sub_rev];exact d _ (by omega)
  rw [h i (by omega),h j (by omega)]
  exact c.side _ (by omega) _ (by omega) hn

lemma interior (m : Longest S r n) (hx : x ∈ S) (a : Hook p n k x r) :
    0 < k ∧ k+1 < n := by
  have hk := a.at_node
  constructor
  · by_contra! h
    obtain ⟨p,hp⟩ := c.reverse.append hx (b.roots hx).2 (by
      intro i hi
      rw [neg_sub_neg]
      exact a.drop _ (by omega) _ (by omega) (by omega))
    exact (Nat.not_succ_le_self n) (m hp)
  by_contra! h
  obtain ⟨p,hp⟩ := c.append hx (b.roots hx).2 (fun i hi =>
    a.drop _ (by omega) _ le_rfl (by omega))
  exact (Nat.not_succ_le_self n) (m hp)

end Chain
end
end PolarHeat.ADE
