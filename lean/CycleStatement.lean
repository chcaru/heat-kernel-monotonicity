/-
A standalone consumer for the unrestricted law, the three signs at the
projection and the positive distribution of time-integrated differences.
-/
import FirstFoot.OpenClassification
import FirstFoot.PhysicalTime
import FirstFoot.SignedEnd

open HeatKernel.FirstFoot HeatKernel.FirstFoot.ThetaRows Finset Real Filter SignType
open scoped Topology

namespace CycleStatement
noncomputable section

variable {m j k : ℕ} {T D : ℝ}

theorem cdf (hm : 0 < m) (hj : 0 < j) (ht : 0 < T) (hD : 0 < D ∧ D < 1)
    (Y : ℤ → ℝ) (ho : StrictMono Y)
    (hp : ∀ i : ℤ, Y (i+↑m) = Y i + 2*T)
    (hs : ∑ i ∈ range m, Y i = (m:ℝ)*T)
    (hz : ∀ i, (Gaussian.common m m).eval T (Y i) = 0)
    (A : ℝ → ℤ → ℝ)
    (ha : ∀ y, 0 < y → y < 1 → ∀ x : ℝ, HasSum (fun k : ℤ => exp ((k+y)*x)*(A y k))
      ((Gaussian.bank m m y 1).eval T x)) :
    let cdf := fun q : IntegerLaw => ∀ i : ℤ,
      HasDerivAt (fun y => ∑' k : ℤ, if k ≤ j then
        (Edge.h (A y) (Y i) - k) * (A y k/A y j) * exp ((k-j:ℝ)*Y i) else 0)
        (-(∑' k : ℤ, if k ≤ i then q.mass k else 0)) D
    cdf (windingLaw hm hj ht hD) ∧
      (∀ q, cdf q → q = windingLaw hm hj ht hD) ∧
      ∀ i, 0 < (windingLaw hm hj ht hD).mass i := by
  let hy : Lower m T Y := ⟨⟨ho,hp⟩,hs,hz⟩
  obtain ⟨hc,hu,hf⟩ := all_turn_cdf hm hj ht hD (Edge.Represents.of_expansion (m := m) (A := A) ha ht)
  exact ⟨hc.cdf hm ht hy,fun q hq => hu q ⟨Y,hy,hq⟩,hf⟩

theorem projection (hj : 0 < j) (hm : j < m) (ht : 0 < T) :
    let mean := ∑' i : ℤ, i*(projectionLaw hj hm ht).mass i
    let S := fun t => deriv (fun y =>
      log (exp (t*(j+y:ℝ)^2/(m+1))*Edge.coeff m t y j/sin (π*y)^m)) ((j:ℝ)/m)
    let σ := sign (2*(j:ℝ)-m)
    (∀ i, 0 < (projectionLaw hj hm ht).mass i) ∧
      HasDerivAt S (2*(mean-j)) T ∧ sign (mean-j) = σ ∧ sign (S T) = σ ∧
      sign (deriv S T) = σ :=
  projection_classification hj hm ht

/-- The same logarithmic slope for any positive normalization, in heat time. -/
theorem heat_time (hj : 0 < j) (hm : j < m) {t : ℝ} (ht : 0 < t)
    (C : ℝ → ℝ) (hc : ∀ s, 0 < s → 0 < C s) :
    let q := projectionLaw hj hm (show 0 < π^2/t by positivity)
    let mean := ∑' i : ℤ, i*q.mass i
    let F := fun s y : ℝ => C s *
      (exp (π^2/s*(j+y:ℝ)^2/(m+1))*Edge.coeff m (π^2/s) y j/sin (π*y)^m)
    let S := fun s => deriv (fun y => log (F s y)) ((j:ℝ)/m)
    HasDerivAt S (2*π^2/t^2*(j-mean)) t ∧
      sign (S t) = sign (2*(j:ℝ)-m) ∧ sign (deriv S t) = sign ((m:ℝ)-2*j) :=
  PhysicalTime.projection hj hm ht hc

theorem middle (hj : 0 < j) (ht : 0 < T) :
    let q := projectionLaw hj (show j < 2*j by omega) ht
    (∀ i : ℤ, q.mass (↑(2*j:ℕ)-i) = q.mass i) ∧ (∑' i : ℤ, i*q.mass i) = (j:ℝ) := by
  have h := (projectionLaw_spec hj (show j < 2*j by omega) ht).1
  have hl : LawFrom (2*j) (j-1) ht (1/2) (projectionLaw hj (show j < 2*j by omega) ht) := by
    rw [half_projection hj] at h
    exact h
  obtain ⟨he,hm⟩ := hl.central hj
  refine ⟨fun i => ?_,hm⟩
  have hs := congrArg (fun q => q.mass i) he
  simp only [IntegerLaw.reflectAt,IntegerLaw.shift,IntegerLaw.flip,neg_sub] at hs
  exact hs

open SignedChange

theorem signed (hm : 0 < m) (hj : 0 < j) (hu : j ≤ m) (hD : 0 < D ∧ D < 1) :
    let f := fun t => if ht : 0 < t then
      (j:ℝ) - (∑' i : ℤ, i*(windingLaw (show 0 < m by omega) hj ht hD).mass i) else 0
    Tendsto (fun x : ℝ × ℝ => 2*(∫ t in x.1..x.2, f t)) ((𝓝[>] (0:ℝ)) ×ˢ atTop)
      (𝓝 (m*(cos (π*D)*π / sin (π*D)) - ((m:ℝ)-j)/D + j/(1-D))) :=
  improper hm hj hu hD

theorem comparison (hm : 0 < m) (hj : 0 < j) (hk : 0 < k) (hlt : j < k) (hu : k ≤ m)
    (ht : 0 < T) (hD : 0 < D ∧ D < 1) :
    let f := fun t => loss hm hk hD t - loss hm hj hD t
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun a => ∫ t in a..T, f t) (𝓝[>] (0:ℝ)) (𝓝 c)) ∧
    Tendsto (fun x : ℝ × ℝ => ∫ t in x.1..x.2, f t) ((𝓝[>] (0:ℝ)) ×ˢ atTop)
      (𝓝 ((k-j:ℝ)/(2*D*(1-D)))) :=
  ⟨⟨_,accumulated_pos (by omega : 0 < m) (Int.ofNat_lt.mpr hlt) ht hD,
    running hm hj hk hD ht⟩,total_contrast hm hj hk (hlt.le.trans hu) hu hD⟩

def p (m : ℕ) (D T : ℝ) (j : ℤ) :=
  (deriv (fun y => log (Edge.coeff m T y j)) D -
    deriv (fun y => log (Edge.coeff m T y (j+1))) D)/2/T

theorem cycle (hm : 0 < m) (ht : 0 < T) (hD : 0 < D ∧ D < 1) (i : ℤ) :
    0 < p m D T i ∧ p m D T (i+↑(m+1:ℕ)) = p m D T i ∧
      ∑ k ∈ range (m+1), p m D T (i+k) = 1 :=
  ⟨mass_pos hm ht hD i,periodic hm ht hD i,probability hm ht hD i⟩

theorem limits (hm : 0 < m) (hj : j < m) (hD : 0 < D ∧ D < 1) :
    Tendsto (fun t => p m D t j) (𝓝[>] (0:ℝ)) (𝓝 (1/(m+1:ℝ))) ∧
    Tendsto (fun t => t*p m D t j) atTop (𝓝 (1/(2*D*(1-D)))) ∧
    Tendsto (fun t => t*(1-p m D t m)) atTop (𝓝 (m/(2*D*(1-D)))) :=
  ⟨uniform hm (y := fun _ => D) (fun _ _ => hD) (fun _ => j),end_mass hm hj hD,end_last hm hD⟩

#print axioms cdf
#print axioms projection
#print axioms heat_time
#print axioms middle
#print axioms signed
#print axioms comparison
#print axioms cycle
#print axioms limits

end
end CycleStatement
