/-
The jets used by both orientations of an adjacent pair.
-/
import FirstFoot.JetFields
import FirstFoot.JetMotion

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

theorem center (f : ℤ → ℝ) (x : ℝ) : series x f x = (total f : ℂ) := by
  rw [series,total,Complex.ofReal_tsum]
  exact tsum_congr fun k => by simp [term]

variable {X : ℤ → ℝ} {S x : ℝ} {p : Jet}

theorem regular_bit (q : IntegerLaw) :
    (moments q.mass).a = 1 ∧ (moments q.mass).b = q.mean :=
  ⟨q.probability.tsum_eq,rfl⟩

theorem simple_bit (h : Tails X) (hs : StrictMono X) (i : ℤ) :
    (alternating (h.law (X i))).b ≠ 0 := by
  have hp := law_rapid h (X i)
  have he := simple_at h hs (X i) i
  rw [canon,(differentiated hp (rapid_D hp) _ _).deriv,show pt (X i) π =
    (X i:ℂ)+halfTurn by rfl, ← series_twist,← D_twist,center] at he
  exact fun hn => he (by rw [show total (D (twist (h.law (X i)).mass)) = 0 from hn,
    Complex.ofReal_zero])

/-- The root and positive-value jets are normalized locally, so no
choice of time-dependent scalar enters their formulas. -/
def AtRoot (h : Tails X) (S : ℝ) (i : ℤ) (p : Jet) :=
  ∃ b, b ≠ 0 ∧ p = (Jet.exponential b (S+1)).mul (alternating (h.law (X i)))

def AtValue (h : Tails X) (S x : ℝ) (p : Jet) :=
  ∃ b, b ≠ 0 ∧ p = (Jet.exponential b (S+1)).mul (moments (h.law x).mass)

theorem AtRoot.invariants {h : Tails X} {i : ℤ} (e : AtRoot h S i p)
    (hs : StrictMono X) : p.Root (drift X i + S) (pull X i) ∧ p.b ≠ 0 := by
  obtain ⟨b,hb,rfl⟩ := e
  have hr := canonical_root h hs (field h) (force_sum h) i
  constructor
  · have he := (Jet.exponential_regular b (S+1)).mul_root hr
    rwa [show S+1+(drift X i-1) = drift X i+S by ring, zero_add] at he
  simp only [Jet.mul,Jet.exponential,hr.1,mul_zero,zero_add]
  exact mul_ne_zero hb (simple_bit h hs i)

theorem AtValue.ratio {h : Tails X} (e : AtValue h S x p) :
    p.b = ((h.law x).mean + (S+1))*p.a ∧ p.a ≠ 0 := by
  obtain ⟨b,hb,rfl⟩ := e
  obtain ⟨ha,hd⟩ := regular_bit (h.law x)
  simp only [Jet.mul,Jet.exponential,ha,hd,mul_one]
  exact ⟨by ring,hb⟩

end Jets

end
end HeatKernel.FirstFoot
