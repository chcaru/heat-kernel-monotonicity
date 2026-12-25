/-
A short consumer of the published theorem. This file imports the library
and restates the claims without using the bundled mean or CDF as goals.
Run from lean/ with lake env lean FirstFootStatement.lean.
-/
import FirstFoot

open Finset Filter
open HeatKernel.FirstFoot HeatKernel.FirstFoot.ThetaRows

namespace FirstFootStatement

variable {n : ℕ} {T : ℝ}

/-- The ordered lift and law exist independently of any bound on the mean. -/
theorem existence (hn : 4 ≤ n) (ht : 0 < T) :
    (∃! Y, Lower (n-1) T Y) ∧ (∃! p, FirstLaw (n-1) ht p) :=
  ⟨DualHeat.lower_exists_unique (by omega) ht, first_law_exists_unique hn ht⟩

/-- The lower determinant has m = n−1 confluent zero turns.
The tail is differentiated in a displacement from D = 1/m. -/
theorem cdf (hn : 4 ≤ n) (ht : 0 < T) (Y : ℤ → ℝ)
    (ho : StrictMono Y) (hp : ∀ i : ℤ, Y (i+↑(n-1:ℕ)) = Y i + 2*T)
    (hs : ∑ i ∈ range (n-1), Y i = ((n-1:ℕ):ℝ)*T)
    (hz : ∀ i, (Gaussian.common (n-1) (n-1)).eval T (Y i) = 0) (j : ℤ) :
    HasDerivAt (Gaussian.tau (n-1) ht (Y j))
      (-(∑' k : ℤ, if k ≤ j then (L₁ hn ht).mass k else 0)) 0 :=
  L₁_cdf hn ht ⟨⟨ho,hp⟩,hs,hz⟩ j

/-- The unshifted Gaussian coefficients exist, are unique and are positive.
There is no choice of Laurent convention in the next statement. -/
theorem coefficients (hn : 4 ≤ n) (ht : 0 < T) (y : ℝ) (hy : 0 < y) (hu : y < 1) :
    (∃! a : ℤ → ℝ, ∀ x : ℝ, HasSum (fun k : ℤ => Real.exp ((k+y)*x)*a k)
      ((Gaussian.bank (n-1) (n-1) y 1).eval T x)) ∧
    (∀ k, 0 < Edge.coeff (n-1) T y k) ∧
    ∀ x, HasDerivAt (fun u => Real.log (∑' k : ℤ,
      Real.exp (k*u) * Edge.coeff (n-1) T y k)) (Edge.h (Edge.coeff (n-1) T y) x) x :=
  ⟨Edge.coeff_unique _ ht _,Edge.coeff_pos (by omega) ht hy hu,fun x =>
    Edge.h_spec (Edge.coeff_rapid _ ht _) (Edge.eval_pos (by omega) ht hy hu x).ne'⟩

/-- The printed formula, differentiated at the actual turn. -/
theorem original_cdf (hn : 4 ≤ n) (ht : 0 < T) (Y : ℤ → ℝ)
    (hY : Lower (n-1) T Y) (j : ℤ) :
    let A := Edge.coeff (n-1) T
    HasDerivAt (fun y => ∑' k : ℤ, if k ≤ 1 then
        (Edge.h (A y) (Y j) - k) * (A y k / A y 1) * Real.exp ((k-1:ℝ)*Y j) else 0)
      (-(∑' k : ℤ, if k ≤ j then (L₁ hn ht).mass k else 0)) (1/((n-1:ℕ):ℝ)) :=
  paper_cdf hn ht hY (Edge.represents_coeff _ _) j

/-- No data about zeros, a law or its moments are required from the caller. -/
theorem conclusion (hn : 4 ≤ n) (ht : 0 < T) :
    (∀ j, 0 < (L₁ hn ht).mass j) ∧ HasSum (L₁ hn ht).mass 1 ∧
    Summable (fun j : ℤ => |(j:ℝ)*(L₁ hn ht).mass j|) ∧
    (∑' j : ℤ, (j:ℝ)*(L₁ hn ht).mass j) < 1 :=
  ⟨(first_mean_of_law hn (L₁_spec hn ht)).1, (L₁ hn ht).probability,
    (L₁ hn ht).integrable.abs, mean_lt_one hn ht⟩

/-- The normalized first coefficient, with no hypothesis on the law or the zeros.
Here T is inverse time. The derivative in the turn comes first. -/
theorem mixed (hn : 4 ≤ n) (ht : 0 < T) :
    let m := n-1
    let F := fun s y : ℝ => Real.exp (s*(1+y)^2/(m+1:ℝ)) *
      Edge.coeff m s y 1 / Real.sin (Real.pi*y)^m
    let slope := fun s => deriv (fun y => Real.log (F s y)) (1/(m:ℝ))
    HasDerivAt slope (2*((∑' j : ℤ, (j:ℝ)*(L₁ hn ht).mass j)-1)) T ∧
      deriv slope T < 0 ∧ StrictAntiOn slope (Set.Ioi 0) := by
  dsimp only
  rw [← Mixed.foot_eq]
  exact ⟨mixed_identity hn ht,mixed_neg hn ht,spatial_strictAntiOn hn⟩

/-- The selected coefficient has a strictly negative log slope from zero
at T = 0+, with positive dilation derivative on a left neighborhood. -/
theorem slope_and_rise (hn : 4 ≤ n) (ht : 0 < T) :
    let m := n-1
    let p := 1/(m:ℝ)
    let G := fun s y : ℝ => Real.exp (s*(1+y)^2/(m+1:ℝ)) *
      Edge.coeff m s y 1 / Real.sin (Real.pi*y)^m
    let slope := fun s => deriv (fun y => Real.log (G s y)) p
    Filter.Tendsto slope (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      slope T < 0 ∧ deriv (G T) p < 0 ∧
      ∀ᶠ y in nhdsWithin p (Set.Iio p), 0 < y ∧ y < p ∧ 0 < (y-p) * deriv (G T) y := by
  refine ⟨?_,?_,profile_negative hn ht,profile_rise hn ht⟩
  · dsimp only
    rw [← Mixed.foot_eq]
    exact spatial_zero_limit (by omega : 3 ≤ n)
  dsimp only
  rw [← Mixed.foot_eq]
  exact spatial_negative hn ht

/-- Two ordinary determinant values on one minimal segment.
The lift is in turns, with one coordinate decreased by a full turn
before the Laurent expansion. Both radii are strictly interior. -/
theorem interior_values (hn : 4 ≤ n) (ht : 0 < T) :
    let d := n-2
    let p := 1/((n-1:ℕ):ℝ)
    ∀ᶠ y in nhdsWithin p (Set.Iio p),
      let w := Radial.lift d y
      let B := fun s (a : ℤ → ℝ) => ∀ x : ℝ, HasSum
        (fun k : ℤ => Real.exp ((k+(s-1+s*y))*x) * a k)
        ((Radial.surface d (s-1) (s*y)).eval T x)
      let D := fun s => Real.sin (Real.pi*(s-1))^d * Real.sin (Real.pi*(s*y))^d *
        Real.sin (Real.pi*(s*y-(s-1)))
      let F := fun s (a : ℤ → ℝ) => d.factorial * Real.pi^d *
        Real.exp (T*(s*(1+y))^2/(↑(d+1:ℕ)+1)) * a 1 / D s
      0 < y ∧ y < p ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, (∑ i, s * w i) = 0 ∧
        ∀ k : Fin (d+2) → ℤ, (∑ i, k i) = 0 →
          (∑ i, (s*w i)^2) ≤ ∑ i, (s*w i+k i)^2) ∧
      ∀ b : ℝ, b < 1 → ∃ u v : ℝ,
        b < u ∧ 0 < u ∧ u < v ∧ v < 1 ∧ D u ≠ 0 ∧ D v ≠ 0 ∧
        (∃! a, B u a) ∧ (∃! c, B v c) ∧
        ∀ a c, B u a → B v c → 0 < F u a ∧ F u a < F v c := by
  dsimp only
  filter_upwards [radial_examples hn ht] with y hy
  refine ⟨hy.1,?_,hy.2.2.2.1,hy.2.2.2.2.2.2⟩
  rw [show n-1 = n-2+1 by omega]
  exact hy.2.1

/-- A convergent series on the traceless integer lattice. The denominator
uses the first nonzero sine term at each coincidence modulo one.
Rows and repeated-turn orders both run in descending order. -/
theorem wrapped_sum (ht : 0 < T) (u : Fin n → ℝ) :
    let r := fun i => ∑ j, if i < j ∧ Real.sin (Real.pi*(u i-u j)) = 0 then 1 else 0
    let f := fun x => if Real.sin (Real.pi*x) = 0 then Real.pi*Real.cos (Real.pi*x)
      else Real.sin (Real.pi*x)
    let d := (∏ i, ((r i).factorial:ℝ)) * ∏ i, ∏ j, if i < j then f (u i-u j) else 1
    d ≠ 0 ∧ HasSum (fun v : {k : Fin n → ℤ // ∑ i, k i = 0} =>
      (Matrix.of fun i j : Fin n => iteratedDeriv (r j)
        (fun x => x^(n-1-i.val)*Real.exp (-T*x^2)) (v.val j+u j)).det / d)
      (Lattice.wrap T u) :=
  ⟨Lattice.normal_ne u,Lattice.wrap_sum u ht⟩

theorem wrapped_symmetries (T : ℝ) (u : Fin n → ℝ) (p : Equiv.Perm (Fin n))
    (k : Fin n → ℤ) (hk : ∑ i, k i = 0) :
    Lattice.wrap T (fun i => u i + k i) = Lattice.wrap T u ∧
    Lattice.wrap T (u ∘ p) = Lattice.wrap T u ∧ Lattice.wrap T (-u) = Lattice.wrap T u :=
  ⟨Lattice.periodic T u k hk,Lattice.symmetric T u p,Lattice.inversion T u⟩

/-- One segment in exactly n coordinates. Its proper subsegments minimize
strictly against every nonzero traceless shift. No heat formula is assumed. -/
theorem wrapped_rise (hn : 4 ≤ n) (ht : 0 < T) :
    ∃ w : Fin n → ℝ, ((∑ i, w i) = 0 ∧ ∀ k : Fin n → ℤ, (∑ i, k i) = 0 →
        (∑ i, (w i)^2) ≤ ∑ i, (w i+k i)^2) ∧
      (∀ s ∈ Set.Ico (0:ℝ) 1, (∑ i, s*w i) = 0 ∧
        ∀ k : Fin n → ℤ, (∑ i, k i) = 0 → k ≠ 0 →
          (∑ i, (s*w i)^2) < ∑ i, (s*w i+k i)^2) ∧
      ∀ b : ℝ, b < 1 → ∃ u v : ℝ, b < u ∧ 0 < u ∧ u < v ∧ v < 1 ∧
        0 < Lattice.wrap T (u • w) ∧ Lattice.wrap T (u • w) < Lattice.wrap T (v • w) :=
  wrapped_increase hn ht

#print axioms existence
#print axioms cdf
#print axioms coefficients
#print axioms original_cdf
#print axioms conclusion
#print axioms mixed
#print axioms slope_and_rise
#print axioms interior_values
#print axioms wrapped_sum
#print axioms wrapped_symmetries
#print axioms wrapped_rise

end FirstFootStatement
