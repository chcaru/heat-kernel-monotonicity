/-
A positive kernel of unit torus mass, vanishing locally uniformly
off the identity as time goes to zero, has the required weak limit.
-/
import FirstFoot.GeometricMass
import FirstFoot.GeometricConcentration

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

def OffPole (K : ℝ → SU n → ℝ) : Prop :=
  ∀ g : SU n, g ≠ 1 →
    Tendsto (fun p : ℝ × SU n => K p.1 p.2) ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0)

theorem phase_one {b : Fin n} {x : Vec n} (h : groupPoint b x = 1) (i : Fin n) :
    zeta (chart b x i) = zeta ((0:Vec n) i) := by
  have hm : point (chart b x) = 1 := congrArg Subtype.val h
  have hi := congrArg (fun M : Mat n => M i i) hm
  rw [zeta_phase,zeta_phase]
  simp only [point,Matrix.diagonal_apply_eq,Function.comp_apply,Matrix.one_apply_eq] at hi
  rw [hi]
  simp [phase]

theorem sample_pair (b : Fin n) {H : SU n → ℝ} (hc : Continuous H) (hm : total b H = 1)
    {P : Vec n → ℂ} (hP : Continuous P) (z : ℂ) :
    (∫ x, (sample b H x:ℂ)*(P x-z) ∂cube n) =
      (∫ x, (H (groupPoint b x):ℂ) * P x * (‖Weyl.delta (chart b x)‖^2:ℝ) ∂cube n) /
        (n.factorial:ℂ) - z := by
  have hs := Complex.continuous_ofReal.comp (sample_cont b hc)
  simp_rw [mul_sub]
  have ha : Integrable (fun x => (sample b H x : ℂ) * P x) (cube n) :=
    cube_int (hs.mul hP)
  have hb : Integrable (fun x => (sample b H x : ℂ) * z) (cube n) :=
    cube_int (hs.mul continuous_const)
  rw [integral_sub ha hb,
    integral_mul_const,integral_complex_ofReal,show (∫ x, sample b H x ∂cube n) = 1 from hm,
    Complex.ofReal_one,one_mul,← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [sample,den,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

variable {b : Fin n} {K : ℝ → SU n → ℝ}

theorem OffPole.sample_limit (h : OffPole K) {x : Vec n} (hx : groupPoint b x ≠ 1) :
    Tendsto (fun p : ℝ × Vec n => sample b (K p.1) p.2) ((𝓝[>] 0) ×ˢ 𝓝 x) (𝓝 0) := by
  have ha : Tendsto (fun p : ℝ × Vec n => K p.1 (groupPoint b p.2))
      ((𝓝[>] 0) ×ˢ 𝓝 x) (𝓝 0) :=
    (h _ hx).comp (tendsto_id.prodMap ((groupPoint_cont b).tendsto x))
  have hc : Tendsto (fun p : ℝ × Vec n => ‖den b p.2‖^2)
      ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 x) (𝓝 (‖den b x‖^2)) :=
    (((den_smooth b).continuous.norm.pow 2).tendsto x).comp tendsto_snd
  simpa only [sample,zero_mul,zero_div] using (ha.mul hc).div_const (n.factorial:ℝ)

theorem OffPole.source (hd : OffPole K) (hc : ∀ s, 0 < s → Continuous (K s))
    (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) (hm : ∀ s, 0 < s → total b (K s) = 1) :
    PointSource b K := by
  intro P hP hphase
  let g := fun x => conj (P (chart b x)) - conj (P 0)
  have hg : Continuous (fun x => conj (P (chart b x))) :=
    continuous_star.comp (hP.comp (chart_cont b))
  have hl : ∀ x ∈ box n, g x = 0 ∨ Tendsto
      (fun p : ℝ × Vec n => sample b (K p.1) p.2) ((𝓝[>] 0) ×ˢ 𝓝 x) (𝓝 0) := by
    intro x _
    by_cases hx : groupPoint b x = 1
    · left
      unfold g
      rw [hphase _ _ (phase_one hx),sub_self]
    · exact Or.inr (hd.sample_limit hx)
  have ha := concentration (W := fun s => sample b (K s))
    (fun s hs => sample_cont b (hc s hs))
    (fun s hs => sample_nonneg b (hp s hs)) hm (hg.sub continuous_const) hl
  have hh := ha.add (tendsto_const_nhds (x := conj (P 0)))
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (congrArg (· + conj (P 0)) (sample_pair b (hc s hs) (hm s hs) hg _)).trans
    (sub_add_cancel _ _)

end
end HeatKernel.FirstFoot.Geometric
