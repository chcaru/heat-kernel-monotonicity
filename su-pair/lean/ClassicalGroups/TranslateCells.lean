/-
Decomposing the integer tuples by common translation separates the centered Casimir from a scalar Gaussian.
-/
import ClassicalGroups.PoissonCell
import ClassicalGroups.WaveSeries

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

open Weyl

def unpack (p : Label n × ℤ) : Fin n → ℤ := fun i => p.1.val i + p.2

theorem retrieve (hn : 0 < n) (p : Label n × ℤ) :
    (∑ i, unpack p i) / (n:ℤ) = p.2 := by
  unfold unpack
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Int.add_mul_ediv_left _ _ (by positivity),Int.ediv_eq_zero_of_lt p.1.property.1 p.1.property.2,
    zero_add]

theorem cells (hn : 0 < n) : Function.Bijective (unpack (n:=n)) := by
  constructor
  · intro p q h
    have e : p.2 = q.2 := by rw [← retrieve hn p,h,retrieve hn]
    refine Prod.ext (Subtype.ext (funext fun i => add_right_cancel (b := p.2) ?_)) e
    simpa only [unpack,e] using congrFun h i
  intro m
  obtain ⟨q,c,hc⟩ := representative hn m
  exact ⟨(q,-c),by ext i; simp [unpack,hc]⟩

theorem size_shift (m : Fin n → ℤ) (k : ℤ) :
    size (fun i => m i + k) = size m := by
  simp [Transitions.size,dimension,vandermonde_product]

def offset (m : Fin n → ℤ) := (((∑ i, m i):ℤ):ℝ) / n - ((n:ℝ)-1)/2

def Q (z : ℂ) (m : Fin n → ℤ) := ∑ i, ((m i:ℂ) + z - ((n:ℂ)-1)/2)^2

theorem Q_shift (hn : 0 < n) (z : ℂ) (p : Label n × ℤ) :
    Q z (unpack p) = (casimir p.1.val:ℂ) + rhoSq n +
      n * ((p.2:ℂ) + (z + offset p.1.val))^2 := by
  let c := (p.2:ℂ) + z - ((n:ℂ)-1)/2
  have he : Q z (unpack p) = (squares p.1.val:ℂ) +
      2 * c * ((∑ i, p.1.val i:ℤ):ℂ) + n * c^2 := by
    have h (i : Fin n) : ((unpack p i:ℂ) + z - ((n:ℂ)-1)/2)^2 =
        (p.1.val i:ℂ)^2 + (2*c) * (p.1.val i:ℂ) + c^2 := by
      simp only [c,unpack,Int.cast_add]
      ring
    simp only [Q,h,sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,squares,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_intCast,
      Int.cast_sum]
  rw [he,casimir,offset]
  unfold c
  push_cast
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

def gaussian (p : ℕ) (t : ℝ) (z : ℂ) (m : Fin n → ℤ) :=
  ((casimir m ^ p * size m^2/n.factorial:ℝ):ℂ) *
    Complex.exp (-(t:ℂ)*(Q z m - rhoSq n))

def tilted (p : ℕ) (t : ℝ) (m : Fin n → ℤ) := casimir m ^ p * mass t m

theorem split (hn : 0 < n) (p : ℕ) (t : ℝ) (z : ℂ) (u : Label n × ℤ) :
    gaussian p t z (unpack u) =
      (tilted p t u.1.val:ℂ) * displaced (n*t) (z + offset u.1.val) u.2 := by
  rw [gaussian,Q_shift hn]
  unfold unpack
  rw [size_shift,energy_shift hn,tilted,Transitions.mass,displaced]
  push_cast
  rw [show -(t:ℂ) * (↑(casimir u.1.val) + ↑(rhoSq n) +
      n * ((u.2:ℂ) + (z + offset u.1.val))^2 - ↑(rhoSq n)) =
      -t * (casimir u.1.val:ℂ) + -((n:ℂ)*t) * ((u.2:ℂ) + (z + offset u.1.val))^2 by ring,
    Complex.exp_add]
  ring
end
end HeatKernel.FirstFoot.Winding
