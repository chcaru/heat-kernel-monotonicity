/-
Recover the two cyclic bounds and the simply connected lattice
from the root list alone.
-/
import PolarHeat.RootLattices
import PolarHeat.ACases

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


structure Family (r m : ℝ) (e : Fin n → V) (R : ι → Factor V) : Prop extends Frame r e where
  mult : 0 < m
  roots : ∀ g : V → ℝ, Function.Even g → g 0 = 0 →
    mass R g = m/2 * ∑ i, ∑ j, g (root r e i j)

namespace Family
variable (h : Family r m e R) (hs : Simple R)
include h hs

lemma check {P : V → Prop} (hp : RootTest P) :
    (∀ k, P (R k).a) ↔ ∀ i j, P (root r e i j) := by
  rw [RootTest.check hs,h.roots _ hp.even (RootTest.zero_iff.mpr hp.zero),
    mul_eq_zero,or_iff_right (half_pos h.mult).ne',
    sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => RootTest.ge _ _)]
  simp [RootTest.all]

lemma lattice : corootSpan R = coroots e := by
  have he (Q : Submodule ℤ V) : corootSpan R ≤ Q ↔ coroots e ≤ Q := by
    rw [coroot_le,h.check hs (test_span Q),coroots,Submodule.span_le]
    constructor
    · rintro hb _ ⟨i,j,rfl⟩
      by_cases hj : i=j
      · rw [hj,sub_self];exact Q.zero_mem
      exact dual_middle h.pos (h.length hj) ▸ hb i j
    intro hb i j
    by_cases hj : i=j
    · simp [root,hj,rescale,corootOf]
    rw [root,dual_middle h.pos (h.length hj)]
    exact hb ⟨i,j,rfl⟩
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

end Family

lemma Frame.weight_of (h : Frame r e) (hi : ∀ i j, ∃ b : ℤ, ⟪root r e i j,x⟫ = b) :
    x ∈ weights e := by
  let j : Fin n := ⟨0,by have := h.rank;omega⟩
  choose b hb using fun i => hi i j
  have he (i) : (b i:ℝ) = atIndex r e x i - atIndex r e x j := by
    rw [← hb,diff]
  have hv : x = ∑ i, b i • e i := by
    apply h.coord_ext
    intro k
    rw [atIndex,atIndex,inner_sum]
    simp only [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,he]
    change atIndex r e x k =
      ∑ i, (atIndex r e x i-atIndex r e x j)*atIndex r e (e i) k
    simp [h.gram,mul_sub,sum_sub_distrib,← sum_mul,h.coord_sum]
    have hn := h.size
    field_simp
    ring
  rw [hv]
  exact Submodule.sum_mem _ fun i _ => (weights e).smul_mem _ (weight _ _)

theorem Family.model (h : Family r m e R) (p : CentralForm R L) :
    Data r m e R L :=
  ⟨h.toFrame,(h.lattice p.toSimple).symm.trans_le p.lower,
    fun _ hz => h.weight_of fun i j => (h.check p.toSimple (test_upper L)).mp p.upper i j _ hz,
    h.mult,h.roots⟩
end
end PolarHeat.TypeA
