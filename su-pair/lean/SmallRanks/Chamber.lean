/-
The true heat kernel is nonincreasing on every ray in either
closed chamber, by the finite comparison and separation at the pole.
-/
import SmallRanks.Initial
import SmallRanks.Testing

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {n : ℕ} {X : Slice n} {E : Scalar} {full : Bool} {x y t : ℝ}

theorem slice_order (hn : 0 < n) (h : Reduction X E) (hg : Gauge full E)
    (h0 : full = false → ∀ x y z, X x y = X x z)
    (hf : Starter full (fun x y => bump (h.group x y)))
    (ht : 0 < t) (hs : ∀ x y, density t (h.group x y) = density t (h.group x (-y)))
    (hc : cell full x y) :
    AntitoneOn (fun s => density t (h.group (s*x) (s*y))) (Set.Icc (0:ℝ) 1) := by
  intro r hr s hs' hrs
  apply point_source hn ht _ _ _ _ (hs _ _) (hs _ _)
  intro k
  obtain ⟨G,hG,he⟩ := bump_mode hn k
  obtain ⟨U,hu⟩ := extend_test h hG 1
  have heq : (fun g : SU n => ((1:ℂ)*G g.val).re) = fun g => bump g^k := by
    funext g
    rw [one_mul,he,Complex.ofReal_re]
  rw [heq] at hu
  have ev := hu.evolution hg h0 (hf.pow (fun _ _ => bump_nonneg _) k)
  have hd := ev.along hg ht hc hr hs' hrs
  simpa only [reflect,hu.future t ht,weighted] using hd

open Wronskians

variable {u : Vec n}

theorem diag_perm (hn : 0 < n) (ht : 0 < t) (hu : ∑ i, u i = 0)
    (p : Equiv.Perm (Fin n)) :
    density t (diag (u ∘ p) ((Equiv.sum_comp p u).trans hu)) = density t (diag u hu) :=
  density_conjugate hn ht _ _ ⟨_,perm_unitary p⟩ (point_perm u p)

theorem sum_neg_zero (hu : ∑ i, u i = 0) : ∑ i, (-u) i = 0 := by
  simp only [Pi.neg_apply,sum_neg_distrib,hu,neg_zero]

theorem diag_neg (hn : 0 < n) (ht : 0 < t) (hu : ∑ i, u i = 0) :
    density t (diag (-u) (sum_neg_zero hu)) = density t (diag u hu) := by
  have he : diag (-u) (sum_neg_zero hu) = (diag u hu)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply Subtype.ext
    change point (-u) * point u = 1
    rw [← point_add,neg_add_cancel,point_zero]
  rw [he,inversion hn ht]

theorem mirror (x y : ℝ) : triple x (-y) = (-triple x y) ∘ Equiv.swap 0 2 := by
  funext i
  fin_cases i
  · change (x + -y)/(2*π) = -((y-x)/(2*π))
    ring
  · change -2 * (-y)/(2*π) = -(-2*y/(2*π))
    ring
  change (-y-x)/(2*π) = -((x+y)/(2*π))
  ring

theorem mirror_density (ht : 0 < t) (x y : ℝ) :
    density t (triple_reduction.group x y) = density t (triple_reduction.group x (-y)) := by
  have hp := diag_perm (by decide : 0 < 3) ht (sum_neg_zero (triple_zero x y)) (Equiv.swap 0 2)
  rw [diag_neg (by decide) ht (triple_zero x y)] at hp
  simp only [Reduction.group,MatrixHeat.diag,mirror x y]
  exact hp.symm

theorem pair_order (ht : 0 < t) (hc : cell false x y) :
    AntitoneOn (fun s => density t (pair_reduction.group (s*x) (s*y))) (Set.Icc (0:ℝ) 1) :=
  slice_order (by decide) pair_reduction gauge_two (fun _ _ _ _ => rfl)
    pair_starter ht (fun _ _ => rfl) hc

theorem triple_order (ht : 0 < t) (hc : cell true x y) :
    AntitoneOn (fun s => density t (triple_reduction.group (s*x) (s*y))) (Set.Icc (0:ℝ) 1) :=
  slice_order (by decide) triple_reduction gauge_three (by simp) triple_starter ht
    (mirror_density ht) hc

end
end HeatKernel.FirstFoot.SmallRanks
