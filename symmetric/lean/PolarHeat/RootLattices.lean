/-
Pass between root lists with multiplicities and the canonical coroot
and coweight lattice tests. Duplicating a sign is unnecessary.
-/
import PolarHeat.RootMass
import PolarHeat.CubeList
import PolarHeat.RootBlocks

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {L Q H : Submodule ℤ V} {x y z : V} {r s l m : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


def corootOf (x : V) := (2 / ‖x‖^2 : ℝ) • x
def corootSpan (R : ι → Factor V) :=
  Submodule.span ℤ (Set.range fun i => corootOf (R i).a)

def integerOn (L : Submodule ℤ V) (x : V) : Prop :=
  ∀ z ∈ L, ∃ k : ℤ, ⟪x,z⟫ = k

structure CentralForm (R : ι → Factor V) (L : Submodule ℤ V) : Prop extends Simple R where
  nonzero : ∀ i, (R i).a ≠ 0
  lower : corootSpan R ≤ L
  upper : ∀ i, integerOn L (R i).a

lemma dual_scaled {c : ℝ} (hr : 0 < r) (hc : 0 < c) (hx : ‖x‖^2 = c*r) :
    corootOf (rescale r x) = (2/c:ℝ) • x := by
  rw [corootOf,rescale,norm_smul,mul_pow,hx,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    smul_smul]
  congr 1
  field_simp

lemma dual_middle (hr : 0 < r) (hx : ‖x‖^2 = 2*r) : corootOf (rescale r x) = x := by
  rw [dual_scaled hr two_pos hx,div_self two_ne_zero,one_smul]

lemma dual_short (hr : 0 < r) (hx : ‖x‖^2 = r) :
    corootOf (rescale r x) = (2:ℤ) • x := by
  rw [dual_scaled hr zero_lt_one (hx.trans (one_mul _).symm),div_one,two_smul,two_smul]

lemma dual_double (hr : 0 < r) (hx : ‖x‖^2 = r) :
    corootOf ((2:ℝ) • rescale r x) = x := by
  rw [show (2:ℝ) • rescale r x = rescale r ((2:ℝ) • x) from smul_comm ..,
    dual_scaled hr (show (0:ℝ)<4 by norm_num) (by
      rw [norm_smul,mul_pow,hx,Real.norm_of_nonneg two_pos.le];ring)]
  module

omit [Fintype ι] in
lemma coroot_le : corootSpan R ≤ Q ↔ ∀ i, corootOf (R i).a ∈ Q := by
  simp [corootSpan,Submodule.span_le,Set.range_subset_iff]

structure RootTest (P : V → Prop) : Prop where
  zero : P 0
  symm : ∀ x, P (-x) ↔ P x

lemma test_span (Q : Submodule ℤ V) : RootTest (fun x => corootOf x ∈ Q) := by
  constructor <;> simp [corootOf]

lemma test_upper (L : Submodule ℤ V) : RootTest (integerOn L) := by
  constructor
  · exact fun _ _ => ⟨0,by simp⟩
  have he (x : V) (h : integerOn L x) : integerOn L (-x) := by
    intro z hz
    obtain ⟨k,hk⟩ := h _ hz
    exact ⟨-k,by simp [inner_neg_left,hk]⟩
  exact fun x => ⟨fun h => neg_neg x ▸ he _ h,he _⟩

namespace RootTest
variable {P : V → Prop}

open Classical in
def miss (P : V → Prop) (x : V) : ℝ := if P x then 0 else 1

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
@[simp] lemma zero_iff : miss P x = 0 ↔ P x := by simp [miss]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
lemma ge (P : V → Prop) (x : V) : 0 ≤ miss P x := by unfold miss;split <;> norm_num

omit [InnerProductSpace ℝ V] in
lemma even (h : RootTest P) : Function.Even (miss P) := by
  intro x
  unfold miss
  rw [h.symm x]

omit [InnerProductSpace ℝ V] in
lemma check (h : Simple R) (P : V → Prop) :
    (∀ i, P (R i).a) ↔ mass R (miss P) = 0 := by
  rw [mass,sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (h.positive i).le (ge _ _))]
  simp [fun i => (h.positive i).ne']

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
lemma all {κ : Type} [Fintype κ] (f : κ → V) :
    (∑ i,miss P (f i)) = 0 ↔ ∀ i,P (f i) := by
  simp [sum_eq_zero_iff_of_nonneg (fun i _ => ge P (f i))]

omit [InnerProductSpace ℝ V] in
lemma pairs (x y : V) :
    pair (miss P) x y = 0 ↔ P (x-y) ∧ P (x+y) := by
  rw [pair,add_eq_zero_iff_of_nonneg (ge _ _) (ge _ _),zero_iff,zero_iff]

end RootTest
end
end PolarHeat
