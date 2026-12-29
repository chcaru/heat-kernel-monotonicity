/-
The vector minimum has an oriented derivative of one sign on the three-coordinate test.
-/
import PolarHeat.EvenMinimum
import PolarHeat.SignedCases

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic


lemma fewer (hm : 0 ≤ m) (hs : 0 ≤ s) (hn : 2 ≤ n) (hd : n = 3 → 0 < s)
    (hp : halfPrice n m s ≤ vectorPrice n m s) : n = 2 := by
  unfold halfPrice vectorPrice at hp
  by_cases h : n = 3
  · have := hd h;rw [h] at hp;norm_num at hp;linarith
  by_contra he
  have ht : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hh := mul_nonneg (show 0 ≤ (n:ℝ)-3 by linarith)
    (show 0 ≤ (n:ℝ)*m by positivity)
  nlinarith

lemma choose_axes (hn : 2 ≤ n) (i : Fin (n+1)) :
    ∃ j k, j ≠ (0:Fin (n+1)) ∧ k ≠ 0 ∧ j ≠ k ∧ weight j k i = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := two hn
  by_cases hz : i = 0
  · exact ⟨1,2,h₁,h₂,h₃,by simp [weight,hz]⟩
  by_cases hi : i = 1
  · exact ⟨1,2,h₁,h₂,h₃,by simp [weight,hi]⟩
  exact ⟨i,1,hz,h₁,hi,by simp [weight]⟩

lemma Chart.vector_slope (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
    (i) (hi : x = rescale r (f i) ∨ x = -rescale r (f i)) :
    waveSlope (point f j k) (direction f j k) x = -π*√3*weight j k i := by
  have hs : sin (2*π*(1/3)) = √3/2 := by
    rw [show 2*π*(1/3) = π-π/3 by ring,sin_pi_sub,sin_pi_div_three]
  have ht : sin (2*π*(2/3)) = -(√3/2) := by
    rw [show 2*π*(2/3) = π/3+π by ring,sin_add_pi,sin_pi_div_three]
  suffices waveSlope (point f j k) (direction f j k) (rescale r (f i)) = -π*√3*weight j k i by
    rcases hi with rfl|rfl <;> simp only [waveSlope_neg,this]
  rw [waveSlope]
  rcases (h.three hj hk he i).1 with ⟨hw,hx,hv⟩|⟨hw,hx,hv⟩|⟨hw,hx,hv⟩ <;>
    rw [hx,hv,hw] <;> first | (rw [hs];ring) | (rw [ht];ring) | ring


theorem Weights.vector_rise [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    [DiscreteTopology (even f)] [IsZLattice ℝ (even f)] (h : Weights r m s f R)
    (d : Law (even f) R D) (hn : 2 ≤ n) (hp : vectorPrice n m s < halfPrice n m s) :
    NormalRise (even f) D.profile := by
  obtain ⟨A,hA,he,⟨w,hw,hnw⟩,hm⟩ := d.first_packet h.attained
  have hz (v) (hv : v ∈ A.S) (hn : v ≠ 0) :=
    (((h.bound (A.integrality hA.periodic hv) hn).2 (hm v hv hn)).resolve_right
      (fun he => hp.not_ge he.1)).2
  obtain ⟨i,hi⟩ := hz w hw hnw
  obtain ⟨j,k,hj,hk,heq,hg⟩ := choose_axes hn i
  apply d.first_rise h.attained.lower (h.foot hj hk heq)
  rw [← he]
  apply ne_of_lt
  apply A.strict
  · intro u hu hne
    obtain ⟨b,hb⟩ := hz u hu hne
    rw [h.vector_slope hj hk heq _ hb,neg_mul,neg_mul,neg_nonpos]
    unfold weight
    split <;> positivity
  refine ⟨w,hw,?_⟩
  rw [h.vector_slope hj hk heq _ hi,hg,mul_one,neg_mul,neg_lt_zero]
  positivity
end
end PolarHeat.ClassicalType
