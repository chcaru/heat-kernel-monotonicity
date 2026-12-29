/-
The actual flat heat law in the spectral calculus, by Parseval on each physical level.
-/
import PolarHeat.FlatExpansion

open Finset Real Filter
open scoped Topology

namespace PolarHeat.FlatLaw
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic Module MeasureTheory

variable [FiniteDimensional ℝ V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) {L : Submodule ℤ V} {x y v : V} {t : ℝ}


lemma diagonal_mode {τ : Type} (D : Spectrum V τ) (i : τ) (x v : V) :
    ((D.step (0,v)).step (0,v)).mode x i = -⟪D.freq i,v⟫^2 * D.mode x i := by
  change (D.coeff i * D.phase i (0,v) * (D.step (0,v)).phase i (0,v) *
    Complex.exp ((⟪D.freq i,x⟫ : ℂ)*Complex.I)).re = _
  rw [Spectrum.phase_apply,Spectrum.phase_apply]
  simp [Spectrum.step,Spectrum.mode]
  ring

lemma layer_eq {τ : Type} (D : Spectrum V τ) (hd : ∀ i, ‖D.freq i‖^2 = D.rate i)
    (r : ℝ) (x : V) : radialOp emptyRoots (D.layer r) x = -r * D.layer r x := by
  simp only [radialOp,Fintype.sum_empty,add_zero,Spectrum.layer_mixed]
  simp only [Spectrum.layer,Spectrum.indices_step,diagonal_mode]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← sum_mul,Finset.sum_neg_distrib,← (D.indices_iff _).mp hi,← hd]
  have he := (stdOrthonormalBasis ℝ V).sum_inner_mul_inner (D.freq i) (D.freq i)
  simp_rw [real_inner_comm (D.freq i) _,← sq,real_inner_self_eq_norm_sq] at he
  rw [he]

lemma equation (ht : 0 < t) (x : V) : HasDerivAt (fun s => (expansion b).profile s x)
    (radialOp emptyRoots ((expansion b).profile t) x) t := by
  let D := expansion b
  have hd (i) : ‖D.freq i‖^2 = D.rate i := by
    simp only [D,expansion,eig,norm_smul,Real.norm_of_nonneg (show 0 ≤ 2*π by positivity)]
    ring
  have hp := (D.extract_op emptyRoots x).2 t ht
  have h := ((D.step (1,0)).extract x).2 t ht
  simp_rw [D.layer_time] at h
  simp_rw [layer_eq D hd] at hp
  exact (h.unique hp) ▸ D.time_derivative ht x

variable [MeasurableSpace V] [BorelSpace V]

theorem law_expansion : Law (periods b) emptyRoots (expansion b) := by
  have h : CentralForm emptyRoots (periods b) :=
    ⟨⟨fun i => i.elim,fun i => i.elim⟩,fun i => i.elim,
      Submodule.span_le.mpr (by rintro _ ⟨i,_⟩;exact i.elim),fun i => i.elim⟩
  refine ⟨⟨h,⟨fun i => rfl,fun i => zero_le_one⟩,?_,fun i => i.elim,
    fun t ht x _ => equation b ht x⟩,fun i => i.elim,⟨Empty.elim,fun i => i.elim⟩,
    fun _ => expansion_pos b,concentrates b⟩
  intro t ht x z hz
  simp only [as_theta b ht,flat_periodic _ t x _ hz]
end
end PolarHeat.FlatLaw
