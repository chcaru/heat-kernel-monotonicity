/-
Interpret all three certificates and obtain uniform and bracket signs for the true analytic functions.
-/
import ClassicalGroups.SpatialInterval

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

variable {p : Plan} {Q : ℤ} {cs ds es : Rows}

def permits (p : Plan) (Q : ℤ) (i j : ℕ) :=
  p.accepts && p.budget 0 && p.budget 3 && p.budget 4 && reserves p.m p.R &&
    fair p.dimension Q && decide (p.dimension*10^8 < i) &&
    decide (p.dimension^2*10^8 < 3*i) && decide (i < j) && decide (j ≤ 128*10^8)

theorem permitted (hp : permits p Q i j = true) (h : p.Tested cs ds es) :
    p.represents 0 cs ∧ p.represents 3 ds ∧ p.represents 4 es ∧
    reserves p.m p.R = true ∧ fair p.dimension Q = true ∧
    (p.dimension:ℝ) < pointAt i ∧ (p.dimension:ℝ)^2 < 3*pointAt i ∧
    pointAt i < pointAt j ∧ pointAt j ≤ 128 := by
  simp only [permits,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h1⟩,h2⟩,h3⟩ := hp
  have he := fun i hi => Plan.audit_spec (h i hi)
  have hc : ∀ i < p.samples, (p.trial i).correct = true := fun i hi => (he i hi).1
  refine ⟨⟨a,b,hc,fun i hi => (he i hi).2.1⟩,⟨a,c,hc,fun i hi => (he i hi).2.2.1⟩,
    ⟨a,d,hc,fun i hi => (he i hi).2.2.2⟩,e,f,?_,?_,?_,?_⟩
  · rw [pointAt,lt_div_iff₀ (by positivity)]
    exact_mod_cast g
  · rw [pointAt,← mul_div_assoc,lt_div_iff₀ (by positivity)]
    exact_mod_cast h1
  · exact div_lt_div_of_pos_right (by exact_mod_cast h2) (by positivity)
  rw [pointAt,div_le_iff₀ (by positivity)]
  exact_mod_cast h3

def G (m : ℕ) := score (↑(m+1:ℕ)) (π^2) (actual m 0)

structure Chain (m : ℕ) (x y : ℝ) : Prop where
  degree : 5 ≤ m+1
  left : (↑(m+1:ℕ):ℝ) < x
  size : (↑(m+1:ℕ):ℝ)^2 < 3*x
  strict : x < y
  shape : ∀ T : ℝ, (↑(m+1:ℕ):ℝ) ≤ T → 0 < CentralCheck.shape (↑(m+1:ℕ)) (G m) T
  smooth : ∀ T : ℝ, (↑(m+1:ℕ):ℝ) ≤ T → DifferentiableAt ℝ (G m) T
  high : 0 < G m x
  low : G m y < 0
  jets : ∀ T : ℝ, x ≤ T → T ≤ y → cubic m T < 0 ∧ 0 < fourth m T

def Certified (m : ℕ) := ∃ l r : ℝ, Chain m l r

theorem chain (hp : permits p Q i j = true) (h : p.Tested cs ds es)
    (hg : signTest p.m (weight p.m 0) Q cs = true)
    (hb : test (pack p.m cs ds es) i j = true) : Certified p.m := by
  obtain ⟨a,b,c,d,e,hl,hd,hm,hr⟩ := permitted hp h
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hb
  refine ⟨pointAt i,pointAt j,(allowed d).1,hl,hd,hm,fun _ ht => lower a d e hg ht,
    ?_,(gradient_ok a d hl.le (segment_ok le_rfl le_rfl) (hm.le.trans hr)).gt h1,
    (gradient_ok a d (hl.trans hm).le (segment_ok le_rfl le_rfl) hr).lt h2,?_⟩
  · intro x hx
    have he := controls a d hx
    have hf := smooth_tail a d hx
    obtain ⟨hs,ht⟩ := estimated_diff p.m 0 cs
    have hu : deriv (actual p.m 0) =ᶠ[𝓝 x] deriv (estimate p.m 0 cs) + deriv (err p.m 0 cs) := by
      rw [split_series a]
      filter_upwards [hf] with t hh
      exact deriv_add (hs t) hh
    have hw : DifferentiableAt ℝ (actual p.m 0) x := by
      rw [split_series a]
      exact (hs x).add he.smooth
    exact (has_score _ _ hw (((ht x).add he.twice).congr_of_eventuallyEq hu)).differentiableAt
  intro t ht hu
  have w := spatial_ok a b c d (hl.le.trans ht) (segment_ok ht hu) (hu.trans hr)
  exact ⟨w.1.lt h3,w.2.gt h4⟩
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
