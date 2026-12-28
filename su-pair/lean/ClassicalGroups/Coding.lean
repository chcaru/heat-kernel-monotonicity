/-
Injective coding of the nonzero labels. Inverting the code recovers the exponents up to their common shift.
-/
import ClassicalGroups.TallSum

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


abbrev Reg (n : ℕ) := {m : Label n // size m.val ≠ 0}

def sorted (m : Reg n) := m.val.val ∘ Tuple.sort m.val.val

theorem sorted_strict (m : Reg n) : StrictMono (sorted m) :=
  (Tuple.monotone_sort _).strictMono_of_injective
    (((nonsingular _).mp m.property).comp (Tuple.sort _).injective)

def amounts (m : Reg n) := (regular (sorted_strict m)).choose

theorem form (m : Reg n) : ∃ c : ℤ, sorted m =
    fun i => (base n + draw (amounts m)) i + c := (regular (sorted_strict m)).choose_spec

def record (u : ℝ) (m : Reg n) : Record n :=
  (Tuple.sort m.val.val, (firstPart u (amounts m),secondPart u (amounts m)),tall u (amounts m))

def decode (v : Record n) : Shape n :=
  (base n + ((v.2.1.1.2-base n)+reflected (v.2.1.2.2-base n)+draw v.2.2)) ∘ v.1.symm

theorem decode_eq (u : ℝ) (m : Reg n) :
    ∃ c : ℤ, ∀ i, m.val.val i = decode (record u m) i + c := by
  have hr (p : Shape n) : reflected (reflected p) = p := by
    ext i; simp [reflected]
  obtain ⟨c,hc⟩ := form m
  refine ⟨c,fun i => ?_⟩
  simp only [decode,record,firstPart,secondPart,add_sub_cancel_left,hr,← draw_add,split]
  have he := congrFun hc ((Tuple.sort m.val.val).symm i)
  simpa only [sorted,Function.comp_apply,Equiv.apply_symm_apply] using he

theorem record_inj (u : ℝ) : Function.Injective (record (n := n) u) := by
  intro m l eq
  obtain ⟨c,hc⟩ := decode_eq u m
  obtain ⟨b,hb⟩ := decode_eq u l
  rw [eq] at hc
  exact Subtype.ext (same_label ⟨c-b,fun i => by rw [hc i,hb i]; ring⟩)

theorem record_pay (hn : 0 < n) {u : ℝ} (hu : 128 ≤ u) (m : Reg n) :
    Transitions.mass (u/n) m.val.val ≤ reserve u (record u m) := by
  have he : Transitions.mass (u/n) m.val.val = Transitions.mass (u/n) (sorted m) := by
    rw [Transitions.mass,Transitions.mass,sorted,permute,Torus.casimir_permute]
  obtain ⟨c,hc⟩ := form m
  rw [he,hc,show Transitions.mass (u/n) (fun i => (base n + draw (amounts m)) i+c) =
    Transitions.mass (u/n) (base n + draw (amounts m)) by
      rw [Transitions.mass,Transitions.mass,size_shift,energy_shift hn]]
  refine (heat_ticket hn (by linarith : 0 < u) (amounts m)).trans ?_
  rw [reserve,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (overhead hn hu _) (by positivity)
end
end HeatKernel.FirstFoot.LateTime
