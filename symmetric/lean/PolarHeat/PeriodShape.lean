/-
Classification of a component by a longest path and at most one extra leaf.
-/
import PolarHeat.PeriodBounds

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ADE
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {S : Set V} {x y z v w q : V} {L : Submodule ℤ V}
    {i j k n : ℕ} {p : ℕ → V}


lemma Chain.no_tail (c : Chain S r p n) (b : Base S L r q) (m : Longest S r n)
    (hx : x ∈ S) (a : Hook p n 1 x r) (hy : y ∈ S) (ho : y ∉ nodes p n) (hne : y ≠ x) :
    ⟪y,x⟫ = 0 := by
  refine (b.obtuse _ hy _ hx hne).resolve_left ?_
  intro h
  let u := fun i => if i = 0 then p 1 - x else p i
  have u0 : u 0 = p 1 - x := if_pos rfl
  have e (i) (hi : 0 < i) : u i = p i := if_neg hi.ne'
  have hn := a.at_node
  have d (i) (hi : 0 < i) (hi' : i ≤ n) : ‖u i-u 0‖^2 = 2*r := by
    rw [e _ hi,u0,sub_sub_eq_add_sub,add_sub_right_comm]
    rcases (show 1 ≤ i from hi).eq_or_lt with he|hi
    · simp [← he,(b.roots hx).2]
    rw [add_comm,norm_add_sq_real,(b.roots hx).2,a.drop _ le_rfl _ hi' hi,
      c.side _ hi' _ hn.le hi.ne']
    ring
  have hu : Chain S r u n := by
    refine ⟨c.length,?_,?_⟩
    · intro i hi
      rw [step,e _ (by omega)]
      by_cases hz : i = 0
      · subst i;simpa [u0]
      rw [e _ (by omega)]
      exact c.mem _ hi
    intro i hi j hj he
    by_cases hj' : j = 0
    · subst j; exact d _ (by omega) hi
    by_cases hi' : i = 0
    · subst i; rw [norm_sub_rev]; exact d _ (by omega) hj
    rw [e _ (by omega),e _ (by omega)]
    exact c.side _ hi _ hj he
  obtain ⟨p,hp⟩ := hu.reverse.append hy (b.roots hy).2 (by
    intro i hi
    rw [neg_sub_neg,Nat.sub_self,e _ (by omega),u0,sub_sub_eq_add_sub,add_sub_right_comm,
      inner_add_right,c.silent b m hx a hy ho hne hn.le (by omega),h,zero_add])
  exact (Nat.not_succ_le_self n) (m hp)

def ClosedPart (S U : Set V) := U ⊆ S ∧ ∀ y ∈ S, y ∉ U → ∀ v ∈ U, ⟪y,v⟫ = 0

inductive Shape (r : ℝ) : Set V → Prop
  | path {S : Set V} {p : ℕ → V} {n : ℕ} (c : Chain S r p n) : Shape r (nodes p n)
  | fork {S : Set V} {p : ℕ → V} {n : ℕ} {x : V} (c : Chain S r p n) (hn : 3 ≤ n) (hs : ‖x‖^2 = 2*r)
      (a : Hook p n 1 x r) : Shape r (insert x (nodes p n))
  | exceptional {S : Set V} {p : ℕ → V} {n : ℕ} {x : V} (c : Chain S r p n) (hn : 5 ≤ n) (hm : n ≤ 7) (hs : ‖x‖^2 = 2*r)
      (a : Hook p n 2 x r) : Shape r (insert x (nodes p n))

lemma Chain.branched (c : Chain S r p n) (b : Base S L r q) (m : Longest S r n)
    (hx : x ∈ S) (a : Hook p n k x r) (hk : k+1+k ≤ n) :
    ∃ U, ClosedPart S U ∧ Shape r U := by
  have h₁ := c.interior b m hx a
  have h₂ := c.short_arm b hx a hk
  refine ⟨insert x (nodes p n),⟨Set.insert_subset hx c.subset,?_⟩,?_⟩
  · intro y hy ho v hv
    have h : y ∉ nodes p n := fun he => ho (Set.mem_insert_of_mem _ he)
    have he : y ≠ x := fun he => ho (he ▸ Set.mem_insert ..)
    rcases hv with rfl|⟨i,(hi : i < n),rfl⟩
    · rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
      · exact c.no_tail b m hx a hy h he
      exact c.no_second b m hx a (by omega) hy h he
    exact c.silent b m hx a hy h he hi.le hi
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact .fork c (by omega) (b.roots hx).2 a
  exact .exceptional c (by omega) (c.long_arm b hx a) (b.roots hx).2 a

theorem Base.component (b : Base S L r q) (hn : S.Nonempty) (hf : S.Finite) :
    ∃ U, ClosedPart S U ∧ Shape r U := by
  obtain ⟨p,n,c,m⟩ := b.longest hn hf
  by_cases h : ∀ y ∈ S, y ∉ nodes p n → ∀ v ∈ nodes p n, ⟪y,v⟫ = 0
  · exact ⟨_,⟨c.subset,h⟩,.path c⟩
  push Not at h
  obtain ⟨x,hx,ho,_,⟨i,(hi : i < n),rfl⟩,he⟩ := h
  by_cases hh : i+1+i ≤ n
  · exact c.branched b m hx (c.hook b hx ho hi he) hh
  have ht := c.reverse.hook b hx (by rwa [Chain.flip_nodes]) (k := n-(i+1))
    (by omega) (by
      simp only [step,neg_sub_neg,show n-(n-(i+1)) = i+1 by omega,
        show n-(n-(i+1)+1) = i by omega]
      exact he)
  exact c.reverse.branched b m hx ht (by omega)
end
end PolarHeat.ADE
