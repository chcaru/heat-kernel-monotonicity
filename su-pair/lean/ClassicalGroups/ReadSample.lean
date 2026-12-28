/-
Decode a single integer sample of one squared-norm block.
-/
import ClassicalGroups.MultiSample

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

namespace Plan

variable {ι : Type} {u : Finset ι} {a : ι → ℤ} {d e : ι → ℕ} {p : Plan}
theorem rad (p : Plan) : p.radix = p.base^(p.D+1) := by rw [radix,base,pow_mul]
theorem rad_pos (p : Plan) : 0 < p.radix := by unfold radix;positivity
theorem weight_pow (p : Plan) (r : ℕ) : p.weight r = p.radix^(p.M*r+1) := by
  rw [weight,radix,stride,← pow_mul]
  ring_nf

theorem mass (hp : 0 < p.samples)
    (hm : 2*(∑ i ∈ u, |a i|) < p.base^p.samples) (hd : ∀ i ∈ u, d i ≤ p.degree) :
    2*∑ i ∈ u, |a i*p.base^d i| < p.radix := by
  have hb := p.positive
  have hh : ∑ i ∈ u, |a i*p.base^d i| ≤ (∑ i ∈ u, |a i|) *p.base^p.degree := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul,abs_pow,abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (hd i hi)) (abs_nonneg _)
  rw [p.rad,show p.D+1 = p.samples+p.degree by unfold D;omega,pow_add]
  linarith only [hh,mul_lt_mul_of_pos_right hm (show 0 < p.base^p.degree by positivity)]

def Residue (p : Plan) (r v : ℕ) (u : Finset ι) (a : ι → ℤ) (d e : ι → ℕ) :=
  (∑ i ∈ u, a i*p.base^d i*p.radix^e i) ≡ (v:ℤ) [ZMOD p.radix^(p.M*r+1+1)]

theorem sample {v : ℕ} {c : Coeffs} (hp : 0 < p.samples)
    (hm : 2*(∑ i ∈ u, |a i|) < p.base^p.samples) (hd : ∀ i ∈ u, d i ≤ p.degree)
    (he : p.Residue r v u a d e) (hc : p.test v r c = true) :
    ∑ i ∈ u, (if e i = p.M*r+1 then a i*p.base^d i else 0) = code p.base c := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,p.weight_pow] at hc
  have hw := mass hp hm hd
  let h (i : ι) := a i*p.base^(d i)
  have hy := read (u:=u) (a:=h) (d:=fun _ => 0) (e:=e) (k:=p.M*r+1) (n:=1) (v:=v)
    (c:=[code p.base c]) p.rad_pos hw (fun _ _ => zero_lt_one)
    (by simpa only [Residue,h,mul_one,add_zero] using he) (by simp)
    (by simp [bounded,hc.1.2]) (by simpa only [mul_one,pow_one,code,mul_zero,add_zero,Int.ModEq]
      using hc.2) 0
  simp only [atReal,pow_zero,mul_one,zero_mul,add_zero,h] at hy
  exact_mod_cast hy

end Plan
end
end HeatKernel.FirstFoot.CentralCheck
