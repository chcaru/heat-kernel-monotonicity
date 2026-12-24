/-
Finite support and the exact jets of the two Bernoulli factors.
-/
import FirstFoot.JetMoment

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

theorem bounded_rapid {p : IntegerLaw} {l r : ℤ} (h : rangeBound p l r) :
    Rapid p.mass := by
  intro x
  refine summable_of_ne_finset_zero (s := Icc l r) fun k hk => ?_
  have e : p.mass k = 0 := by
    by_contra hn
    exact hk (mem_Icc.mpr (h k hn))
  simp [stretch,e]

theorem flip_range {a : ℝ} (ha : 0 < a) : rangeBound (bern ha).flip (-1) 0 := by
  intro k hk
  have he := bit_range ha (-k) hk
  omega

def Two (f : ℤ → ℝ) (d : ℤ) := ∀ k, k ≠ 0 → k ≠ d → f k = 0

variable {d : ℤ} {f : ℤ → ℝ}

theorem Two.diff (h : Two f d) : Two (D f) d := by
  intro k h0 hd
  rw [D,h k h0 hd,mul_zero]

theorem Two.total_eq (h : Two f d) (hd : d ≠ 0) :
    total f = f 0 + f d := by
  rw [total,tsum_eq_sum (s := {0,d})]
  · simp [hd.symm]
  · simpa [Two] using h

theorem Two.jet (h : Two f d) (hd : d ≠ 0) :
    moments f = ⟨f 0+f d, d*f d, (d:ℝ)^2*f d, (d:ℝ)^3*f d, (d:ℝ)^4*f d⟩ := by
  rw [moments,h.total_eq hd,h.diff.total_eq hd,h.diff.diff.total_eq hd,
    h.diff.diff.diff.total_eq hd,h.diff.diff.diff.diff.total_eq hd]
  simp only [D,Int.cast_zero,zero_mul,zero_add]
  congr 1 <;> ring

def atomJet (a : ℝ) : Jet :=
  ⟨(1-a)/(1+a), -a/(1+a), -a/(1+a), -a/(1+a), -a/(1+a)⟩

def reflect (p : Jet) : Jet := ⟨p.a,-p.b,p.c,-p.d,p.e⟩

theorem forward {a : ℝ} (ha : 0 < a) : alternating (bern ha) = atomJet a := by
  have h : Two (twist (bern ha).mass) 1 := by
    intro k hk hl
    simp [twist,bern,bit,hk,hl]
  rw [alternating,h.jet one_ne_zero]
  simp [atomJet,twist,bern,bit,add_div,neg_div,sub_eq_add_neg]

theorem backward {a : ℝ} (ha : 0 < a) :
    alternating (bern ha).flip = reflect (atomJet a) := by
  have h : Two (twist (bern ha).flip.mass) (-1) := by
    intro k hk hl
    simp [twist,bern,bit,IntegerLaw.flip,hk,show -k ≠ 1 by omega]
  rw [alternating,h.jet (by decide)]
  norm_num [reflect,atomJet,twist,bern,bit,IntegerLaw.flip,add_div,neg_div,sub_eq_add_neg]

theorem origin : alternating point = Jet.exponential 1 0 := by
  have h : Two (twist point.mass) 1 := by
    intro k hk _
    simp [twist,point,hk]
  rw [alternating,h.jet one_ne_zero]
  norm_num [Jet.exponential,twist,point]

end Jets

end
end HeatKernel.FirstFoot
