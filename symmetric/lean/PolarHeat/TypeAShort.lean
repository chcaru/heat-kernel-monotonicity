/-
The length obstruction for all intermediate type A lattices.
-/
import PolarHeat.TypeAVertices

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


lemma central_half {Q H : Submodule ℤ V} (c : CentralTests R L Q) (hh : Q ≤ H)
    (hz : Outside L H z) (hx : x ∈ Q) (hp : 0 < ‖x‖^2) (he : 2 * ⟪x,z⟫ = ‖x‖^2) :
    2*‖z‖^2 ≤ ‖x‖^2 := by
  have hj : ‖(1/2:ℝ) • x‖^2 = ‖x‖^2/4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)];ring
  have hn : (1/2:ℝ) • x ≠ 0 := fun e => by rw [e,norm_zero] at hj;nlinarith
  have hb := c.length H hh z hz ((1/2:ℝ) • x)
    (by rwa [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]) hn
    (by rw [hj,real_inner_smul_left];linarith)
  linarith

lemma Data.small (d : Data r m e R L) (c : CentralTests R L (coroots e))
    (hz : Outside L (coroots e) (vertex e s)) (hp : 0 < s.card) (hn : s.card < n) :
    s.card * (n-s.card) ≤ n := by
  obtain ⟨i,hi⟩ := card_pos.mp hp
  obtain ⟨j,hj'⟩ := card_pos.mp (show 0 < sᶜ.card by rw [card_compl,Fintype.card_fin];omega)
  have hj := mem_compl.mp hj'
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have he : 2 * ⟪e i - e j,vertex e s⟫ = ‖e i - e j‖^2 := by
    rw [inner_sub_left,d.length hij,d.value,d.value,d.entry,d.entry,if_pos hi,if_neg hj];ring
  have hu := central_half c le_rfl hz (coroot e i j)
    (by rw [d.length hij];exact mul_pos two_pos d.pos) he
  rw [d.norm,d.length hij] at hu
  have hv : (s.card:ℝ) * (1 - s.card/(n:ℝ)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ d.pos
    linarith
  have hw : (s.card:ℝ) * (n-s.card) ≤ n := by
    have := d.size
    field_simp at hv
    linarith
  exact_mod_cast (show (s.card:ℝ) * ↑(n-s.card) ≤ n by rwa [Nat.cast_sub hn.le])


omit [InnerProductSpace ℝ V] in
lemma full (lo : coroots e ≤ L) (hi : L ≤ weights e) (h : e i ∈ L) : L = weights e := by
  refine le_antisymm hi (Submodule.span_le.mpr ?_)
  rintro _ ⟨j,rfl⟩
  simpa using L.add_mem (lo (coroot e j i)) h

lemma sizes {a : ℕ} (hr : 4 ≤ n) (ha : 1 < a) (hb : a+1 < n)
    (he : a*(n-a) ≤ n) : n = 4 ∧ a = 2 := by
  have hx : (2:ℤ) ≤ a := by omega
  have hy : (2:ℤ) ≤ ↑(n-a) := by omega
  have hz : (a:ℤ)*↑(n-a) ≤ n := by exact_mod_cast he
  rw [Nat.cast_sub (by omega)] at hy hz
  have ht : (n:ℤ) ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  omega

lemma Data.options [FiniteDimensional ℝ V] [DiscreteTopology L]
    (d : Data r m e R L) (c : CentralTests R L (coroots e)) :
    L = coroots e ∨ L = weights e ∨
    (n = 4 ∧ ∃ i j, i ≠ j ∧ e i + e j ∈ L) := by
  by_cases hl : L ≤ coroots e
  · exact .inl (le_antisymm hl d.lo)
  right
  obtain ⟨z,hz⟩ := outside_exists d.lo hl
  have hc : InCell (coroots e) z := cell_iff.mpr fun _ => hz.bound
  obtain ⟨s,hp,hn,rfl⟩ := d.subset_value (d.hi hz.mem) (d.q_width hc) hz.nonzero
  by_cases h : s.card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    exact .inl (full d.lo d.hi (i := i) (by simpa [hi,vertex] using hz.mem))
  by_cases h' : s.card+1 = n
  · obtain ⟨i,hi⟩ := card_eq_one.mp (show sᶜ.card = 1 by rw [card_compl,Fintype.card_fin]; omega)
    have hm : vertex e sᶜ ∈ L := by rw [d.complement]; exact L.neg_mem hz.mem
    exact .inl (full d.lo d.hi (i := i) (by simpa [hi,vertex] using hm))
  obtain ⟨hn',hs⟩ := sizes d.rank (by omega) (by omega) (d.small c hz hp hn)
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hs
  exact .inr ⟨hn',i,j,hij,by simpa [he,vertex,hij] using hz.mem⟩
end
end PolarHeat.TypeA
