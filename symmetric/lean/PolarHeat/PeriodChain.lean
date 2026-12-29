/-
Longest paths in the graph of simple periods, encoded by equilateral simplices.
-/
import PolarHeat.SimplePeriods

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ADE
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {S : Set V} {x y z v w q : V} {L : Submodule ℤ V}
    {i j k n : ℕ} {p : ℕ → V}


def step (p : ℕ → V) (i : ℕ) := p (i+1) - p i

def nodes (p : ℕ → V) (n : ℕ) := step p '' Set.Iio n

structure Chain (S : Set V) (r : ℝ) (p : ℕ → V) (n : ℕ) : Prop where
  length : 0 < n
  mem : ∀ i < n, step p i ∈ S
  side : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ‖p i - p j‖^2 = 2*r

namespace Chain
variable (c : Chain S r p n)
include c

omit [InnerProductSpace ℝ V] in
lemma subset : nodes p n ⊆ S := by
  rintro _ ⟨i,hi,rfl⟩
  exact c.mem i hi

omit [InnerProductSpace ℝ V] c in
lemma node (hi : i < n) : step p i ∈ nodes p n := ⟨i,hi,rfl⟩

omit [InnerProductSpace ℝ V] in
lemma distance (hi : i ≤ n) (hj : j ≤ n) :
    ‖p i - p j‖^2 = if i = j then 0 else 2*r := by
  split
  · subst j; simp
  exact c.side _ hi _ hj ‹_›

omit c in
lemma quad {a b d e : ℕ} (_ha : a ≤ n) (_hb : b ≤ n) (_hd : d ≤ n) (_he : e ≤ n) :
    2 * ⟪p a - p b,p d - p e⟫ =
    ‖p a-p e‖^2 + ‖p b-p d‖^2 - ‖p a-p d‖^2 - ‖p b-p e‖^2 := by
  simp only [inner_sub_left,inner_sub_right,norm_sub_sq_real]
  ring

lemma gram (hi : i < n) (hj : j < n) :
    ⟪step p i,step p j⟫ = if i = j then 2*r else
      if i+1 = j ∨ j+1 = i then -r else 0 := by
  have h := quad (p := p) (n := n) hi (Nat.le_of_lt hi) hj (Nat.le_of_lt hj)
  rw [c.distance hi hj.le,c.distance hi.le hj,c.distance hi hj,c.distance hi.le hj.le] at h
  unfold step
  split_ifs at h ⊢ <;> first | omega | linarith

lemma bound (hr : 0 < r) (hf : S.Finite) : n ≤ S.ncard := by
  letI : Fintype S := hf.fintype
  let f : Fin n → S := fun i => ⟨_, c.mem _ i.isLt⟩
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    by_contra hn
    have e : step p i = step p j := congrArg Subtype.val he
    have h := c.gram i.isLt j.isLt
    rw [e,c.gram j.isLt j.isLt,if_pos rfl,if_neg hn] at h
    split at h <;> linarith
  simpa [Nat.card_eq_fintype_card,Set.ncard_def] using Fintype.card_le_of_injective f hinj

omit [InnerProductSpace ℝ V] in
lemma reverse : Chain S r (fun i => -p (n-i)) n := by
  refine ⟨c.length,fun i hi => ?_,fun i hi j hj hn => ?_⟩
  · simpa only [step,neg_sub_neg,show n-(i+1)+1 = n-i by omega] using c.mem (n-(i+1)) (by omega)
  rw [neg_sub_neg]
  exact c.side _ (by omega) _ (by omega) (by omega)

omit [InnerProductSpace ℝ V] c in
lemma flip_nodes : nodes (fun i => -p (n-i)) n = nodes p n := by
  ext x
  constructor <;> rintro ⟨i,(hi : i < n),rfl⟩
  · exact ⟨n-(i+1),show n-(i+1) < n by omega,by
      simp only [step,neg_sub_neg,show n-(i+1)+1 = n-i by omega]⟩
  exact ⟨n-(i+1),show n-(i+1) < n by omega,by
    simp only [step,neg_sub_neg,show n-(n-(i+1)) = i+1 by omega,
      show n-(n-(i+1)+1) = i by omega]⟩

end Chain

def Longest (S : Set V) (r : ℝ) (n : ℕ) :=
  ∀ ⦃p m⦄, Chain S r p m → m ≤ n

lemma Base.longest (b : Base S L r q) (hn : S.Nonempty) (hf : S.Finite) :
    ∃ p n, Chain S r p n ∧ Longest S r n := by
  classical
  obtain ⟨x,hx⟩ := hn
  let P := fun m => ∃ p, Chain S r p m
  have h : P 1 := by
    refine ⟨fun i => if i = 0 then 0 else x,one_pos,?_,?_⟩
    · intro i hi
      have : i = 0 := by omega
      simpa [this,step]
    intro i hi j hj he
    interval_cases i <;> interval_cases j <;> first | contradiction | simp [(b.roots hx).2]
  have he : 1 ≤ S.ncard := h.choose_spec.bound b.minimum.pos hf
  obtain ⟨p,hp⟩ := Nat.findGreatest_spec he h
  exact ⟨p,_,hp,fun _ _ c => Nat.le_findGreatest (c.bound b.minimum.pos hf) (show P _ from ⟨_,c⟩)⟩
end
end PolarHeat.ADE
