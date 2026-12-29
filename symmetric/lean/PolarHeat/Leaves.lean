/-
The D₄ chamber spans the full lattice. Reflections perpendicular
to differences of leaves transpose them and fix the remaining periods.
-/
import PolarHeat.Claw

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Claw

variable {r : ℝ} {x a b c : V}

lemma support (x a b c : V) :
    ∀ z ∈ Submodule.span ℤ ({x,a,b,c} : Set V), z ∈ space (axes x a b c) := by
  let f := axes x a b c
  let W := space f
  have h0 : (2 : ℝ) • x - (a+b+c) ∈ W := space_mem f 0
  have h1 : a+b+c ∈ W := space_mem f 1
  have h2 : a+b - (2 : ℝ) • c ∈ W := space_mem f 2
  have h3 : a-b ∈ W := space_mem f 3
  have hm {v z : V} (h : v ∈ W) (k : ℝ) (e : k • v = z) : z ∈ W := e ▸ W.smul_mem k h
  have hx : x ∈ W := hm (W.add_mem h0 h1) (1/2) (by module)
  have hc : c ∈ W := hm (W.sub_mem h1 h2) (1/3) (by module)
  have ha : a ∈ W := hm (W.add_mem (W.sub_mem h1 hc) h3) (1/2) (by module)
  have hb : b ∈ W := hm (W.sub_mem (W.sub_mem h1 hc) h3) (1/2) (by module)
  apply space_support
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_imp, forall_and, forall_eq]
  exact ⟨hx,ha,hb,hc⟩

lemma leaf {w : Mirror V} {k : ℝ} (hk : k ≠ 0) (hn : w.n = k • (a-b))
    (hx : ⟪x,a⟫ = ⟪x,b⟫) (he : ‖a‖ ^ 2 = ‖b‖ ^ 2)
    (hc : ⟪a,c⟫ = ⟪b,c⟫) :
    ∀ z ∈ Submodule.span ℤ ({x,a,b,c} : Set V),
      w.linear z ∈ Submodule.span ℤ ({x,a,b,c} : Set V) := by
  apply preserved
  have ex : w.linear x = x := mirror_fixes (by
    rw [hn, real_inner_smul_left, inner_sub_left, real_inner_comm x a, real_inner_comm x b,
      hx, sub_self, mul_zero])
  have ec : w.linear c = c := mirror_fixes (by
    rw [hn, real_inner_smul_left, inner_sub_left, hc, sub_self, mul_zero])
  have ea : w.linear a = b := mirror_swap hk hn he
  have eb : w.linear b = a := mirror_swap (neg_ne_zero.mpr hk) (by rw [hn]; module) he.symm
  intro z hz
  apply Submodule.subset_span
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with e|e|e|e <;> rw [e] <;> simp [ex,ea,eb,ec]

lemma bound (g : Claw r x a b c) : ∑ i, r / ‖axes x a b c i‖ ^ 2 ≤ 1 := by
  simp only [g.lengths]
  rw [Fin.sum_univ_four]
  change r / (2 * r) + r / (6 * r) + r / (12 * r) + r / (4 * r) ≤ 1
  have hr := g.hp
  field_simp
  norm_num

end Claw
end
end PolarHeat
