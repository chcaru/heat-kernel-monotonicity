/-
A spectral frame for an arbitrary determinant-one isometry respecting
the structure. Nonregular and antipodal eigenvalues are included.
-/
import ClassicalGroups.Diagonalization
import ClassicalGroups.Rays

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {T : Anti E} {U : Motion E} {r e : ℕ}

abbrev Axis (r e : ℕ) := (Fin r ⊕ Fin r) ⊕ Fin e

def doubled (e : ℕ) (θ : Coord r) : Axis r e → ℝ :=
  Sum.elim (Sum.elim θ (fun i => -θ i)) (fun _ => 0)

def cis (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis,add_mul,Complex.exp_add]

@[simp] theorem cis_neg (x : ℝ) : cis (-x) = conj (cis x) := by
  rw [cis,cis,← Complex.exp_conj]
  simp

@[simp] theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

@[simp] theorem cis_re (x : ℝ) : (cis x).re = cos x := Complex.exp_ofReal_mul_I_re _

theorem cis_unit {z : ℂ} (h : ‖z‖ = 1) : cis z.arg = z := by
  simpa [cis,h] using Complex.norm_mul_exp_arg_mul_I z

structure Frame (T : Anti E) (r e : ℕ) where
  b : OrthonormalBasis (Axis r e) ℂ E
  mate : ∀ i, T (b (.inl (.inl i))) = b (.inl (.inr i))
  axis : ∀ j, T (b (.inr j)) = b (.inr j)

def Diagonal (b : Frame T r e) (U : Motion E) (θ : Coord r) :=
  ∀ i, U (b.b i) = cis (doubled e θ i) • b.b i

def Principal (θ : Coord r) := ∀ i, |θ i| ≤ π

theorem principal_arg (z : ℂ) : |z.arg| ≤ π :=
  abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩

namespace Packet

variable [FiniteDimensional ℂ E] (A : Packet T U)

def orientedCols : Axis A.list.r (countAxis A.p) → E :=
  Sum.elim A.list.columns (fun _ => A.p)

omit [FiniteDimensional ℂ E] in
theorem oriented_orth : Orthonormal ℂ A.orientedCols :=
  ortho_sum A.list.columns_orth (axis_orth A.p_axis) (fun i _ =>
    inner_eq_zero_symm.mp (A.list.columns_free A.p_free i))

theorem oriented_frame (h : Respects T U) (hs : A.space = ⊥)
    (hd : determinant U = 1) (hr : 0 < A.list.r) :
    ∃ (b : Frame T A.list.r (countAxis A.p)) (θ : Coord A.list.r),
      Principal θ ∧ Diagonal b U θ := by
  have hn := A.oriented h hs hd
  have he := A.full_size hs
  haveI : Nonempty (Axis A.list.r (countAxis A.p)) := ⟨.inl (.inl ⟨0,hr⟩)⟩
  have hc : Fintype.card (Axis A.list.r (countAxis A.p)) = Module.finrank ℂ E := by
    rw [← he,size,hn]
    have hh : countAxis (0 : E) = 0 := by simp [countAxis]
    simp [Axis,hh,two_mul]
  let b := OrthonormalBasis.mk A.oriented_orth
    (A.oriented_orth.linearIndependent.span_eq_top_of_card_eq_finrank hc).ge
  have hb (i) : b i = A.orientedCols i := by simp [b]
  have hm (i) : T (b (.inl (.inl i))) = b (.inl (.inr i)) := by rw [hb,hb]; rfl
  have ha (i) : T (b (.inr i)) = b (.inr i) := by rw [hb]; exact A.p_real
  refine ⟨⟨b,hm,ha⟩, fun i => (A.list.z i).arg, fun i => principal_arg _,?_⟩
  intro i
  change U (b i) = _ • b i
  rw [hb]
  rcases i with (i|i)|i
  · have hz := eig_unit (A.list.orth.ne_zero i) (A.list.action i)
    change U (A.list.v i) = cis (A.list.z i).arg • A.list.v i
    rw [cis_unit hz,A.list.action]
  · have hz := eig_unit (A.list.orth.ne_zero i) (A.list.action i)
    change U (T (A.list.v i)) = cis (-(A.list.z i).arg) • T (A.list.v i)
    rw [cis_neg,cis_unit hz,eig_mate h (A.list.action i)]
  · change U A.p = cis 0 • A.p
    rw [cis_zero,one_smul,A.p_action]

end Packet

theorem diagonal [FiniteDimensional ℂ E] (h : Respects T U) (hd : determinant U = 1)
    (hr : 0 < r) (he : e ≤ 1) (hn : Module.finrank ℂ E = 2*r + e) :
    ∃ (b : Frame T r e) (θ : Coord r), Principal θ ∧ Diagonal b U θ := by
  obtain ⟨A,hs⟩ := Packet.full h
  have hh := A.full_size hs
  rw [Packet.size, A.oriented h hs hd, show countAxis (0 : E) = 0 by simp [countAxis]] at hh
  have := axis_bound A.p
  have er : r = A.list.r := by omega
  have ee : e = countAxis A.p := by omega
  subst r e
  exact A.oriented_frame h hs hd hr
end Polar
end
end HeatKernel.ClassicalGroups
