/-
An algebraic exponent in a finite Galois extension cannot have exponential minus one.
-/
import PolarHeat.CommonAnnihilator
import PolarHeat.ConjugatePolynomial
import PolarHeat.IntegerErrorBound

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

open scoped Classical
variable [FiniteDimensional ℚ K] (a : K) (j : K →ₐ[ℚ] ℂ)

theorem exp_ne [IsGalois ℚ K] : Complex.exp (j a) ≠ -1 := by
  intro he
  obtain ⟨f,hf,hs⟩ := common_polynomial a j
  obtain ⟨c,hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  obtain ⟨b,hb,hd⟩ := denominator a
  obtain ⟨p,hp,ht,hb',hz',hl⟩ := large_prime b f.natDegree (zeros a)
    (f.eval 0).natAbs (active a).card c
  obtain ⟨n,hn,g,hg,ha⟩ := hc p ht hp
  obtain ⟨m,hm⟩ := integral_value a j hd (p := g)
    (le_trans hg (Nat.sub_le (p*f.natDegree) 1))
  have hn' := residual_ne hp hb (zeros_pos a) hb' hz' hn (p*f.natDegree) m
  have hv := integer_lower (relation a j he) hm hn'
  exact hl.not_ge (hv.trans (error_upper (fun i hi => ha (hs i hi))))

end
end PolarHeat.RationalTest
