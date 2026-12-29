/-
Read weighted root data by testing on even functions. Vanishing multiplicities add no active root.
-/
import PolarHeat.Enlargement

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


variable {ι : Type} [Fintype ι] {R : ι → Factor V} {T : V ≃ₗᵢ[ℝ] V}

structure Simple (R : ι → Factor V) : Prop where
  positive : ∀ i, 0 < (R i).m
  distinct : ∀ i j, (R i).a = (R j).a ∨ (R i).a = -(R j).a → i = j

def mass (R : ι → Factor V) (g : V → ℝ) := ∑ i, (R i).m * g (R i).a

def InvariantMass (R : ι → Factor V) (T : V ≃ₗᵢ[ℝ] V) :=
  ∀ g : V → ℝ, Function.Even g → mass R (g ∘ T) = mass R g

open Classical in
def atom (a b : V) : ℝ := if a = b ∨ a = -b then 1 else 0

omit [InnerProductSpace ℝ V] in
lemma atom_even (a : V) : Function.Even (atom a) := by
  intro b
  unfold atom
  rw [neg_neg]
  split_ifs <;> tauto

lemma Simple.singleton (h : Simple R) (T : V ≃ₗᵢ[ℝ] V) (i : ι) :
    mass R (atom (T (R i).a) ∘ T) = (R i).m := by
  unfold mass
  rw [sum_eq_single i]
  · simp [atom]
  · intro j _ he
    have ht : ¬(T (R i).a = T (R j).a ∨ T (R i).a = -T (R j).a) := by
      rw [← map_neg]
      exact fun e => he (h.distinct i j (e.imp (fun hv => T.injective hv) (fun hv => T.injective hv))).symm
    simp only [Function.comp_apply,atom,if_neg ht,mul_zero]
  simp

lemma Simple.weight (h : Simple R) (a : V) (h' : 0 < mass R (atom a)) :
    ∃ i, (a = (R i).a ∨ a = -(R i).a) ∧ mass R (atom a) = (R i).m := by
  have he : ∃ i, (a = (R i).a ∨ a = -(R i).a) := by
    by_contra! hn
    have hz : mass R (atom a) = 0 := sum_eq_zero fun i _ => by simp [atom,(hn i).1,(hn i).2]
    exact h'.ne hz.symm
  obtain ⟨i,hi⟩ := he
  refine ⟨i,hi,?_⟩
  have ee : atom a = atom (R i).a := by
    rcases hi with rfl|h'
    · rfl
    funext b
    rw [h']
    unfold atom
    rw [neg_eq_iff_eq_neg,neg_inj]
    split_ifs <;> tauto
  rw [ee]
  exact h.singleton (LinearIsometryEquiv.refl ℝ V) i


lemma Simple.permutes (h : Simple R) (hs : InvariantMass R T) : Permutes R T := by
  have he (i) : ∃ j, Matches T (R i) (R j) := by
    have hv := h.singleton T i
    rw [hs _ (atom_even _)] at hv
    obtain ⟨j,hj,hm⟩ := h.weight _ (hv.symm ▸ h.positive i)
    exact ⟨j,hv.symm.trans hm,hj⟩
  choose e he using he
  have hi : Function.Injective e := by
    intro i j hij
    apply h.distinct
    have ha := (he i).2
    rw [hij] at ha
    suffices T (R i).a = T (R j).a ∨ T (R i).a = -T (R j).a by
      rw [← map_neg] at this
      exact this.imp (fun h₁ => T.injective h₁) (fun h₁ => T.injective h₁)
    rcases ha with h1|h1 <;> rcases (he j).2 with h2|h2 <;> simp [h1,h2]
  exact ⟨Equiv.ofBijective e hi.bijective_of_finite,he⟩
end
end PolarHeat.PDE
