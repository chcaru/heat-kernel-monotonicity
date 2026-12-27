/-
Multiplying the Weyl denominator by the trace changes just one
exponent. The same computation with the opposite sign gives the
dual character. The equalities extend across repeated eigenvalues.
-/
import CommonRay.Minimum

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

variable {u : Vec n}

def traceWave (k : ℤ) (u : Vec n) : ℂ := ∑ j, oscillation k (u j)

def spike (k : ℤ) (i : Fin n) : Fin n → ℤ :=
  fun j => staircase n j + if j = i then k else 0

theorem wave_spike (k : ℤ) (i : Fin n) (u : Vec n) (p : Equiv.Perm (Fin n)) :
    wave (spike k (p i) ∘ p) u =
      wave (staircase n ∘ p) u * oscillation k (u i) := by
  have he (j : Fin n) : oscillation (if p j = p i then k else 0) (u j) =
      if j = i then oscillation k (u j) else 1 := by
    simp only [p.apply_eq_iff_eq]
    split <;> simp [Weyl.oscillation,Weyl.freq]
  simp only [Weyl.wave,Function.comp_apply,spike,← osc_add,he,prod_mul_distrib]
  simp

theorem alternate_spikes (k : ℤ) (u : Vec n) :
    ∑ i, alternant (spike k i) u = traceWave k u * Weyl.delta u := by
  simp only [Weyl.delta,alternant_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← Equiv.sum_comp p (fun i => ((Equiv.Perm.sign p:ℤ):ℂ) * wave (spike k i ∘ p) u)]
  simp only [wave_spike,traceWave,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem vanish {m : Fin n → ℤ} {i j : Fin n} (hne : i ≠ j) (he : m i = m j) (u : Vec n) :
    alternant m u = 0 := by
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp [he]

theorem shift_alt (m : Fin n → ℤ) (c : ℤ) (hu : ∑ i, u i = 0) :
    alternant (fun i => m i + c) u = alternant m u := by
  simp only [alternant_sum,Weyl.wave,Function.comp_apply,← osc_add,prod_mul_distrib,
    uniform_phase hu,mul_one]

theorem first_alt (hn : 0 < n) (u : Vec n) :
    alternant (step n 1) u = traceWave 1 u * Weyl.delta u := by
  let z : Fin n := ⟨0,hn⟩
  have he : step n 1 = spike 1 z := by
    funext i
    simp only [step,spike,z,Fin.ext_iff]
    split_ifs <;> omega
  rw [he,← alternate_spikes,sum_eq_single z]
  · intro j _ hj
    have h₀ : j.val ≠ 0 := fun e => hj (Fin.ext e)
    let a : Fin n := ⟨j.val-1,by omega⟩
    have hne : a ≠ j := by intro e; have h := congrArg Fin.val e; simp only [a] at h; omega
    apply vanish hne
    simp only [spike,hne,if_false,if_true,staircase,consecutive,a]
    omega
  · simp

theorem last_alt (hn : 0 < n) (hu : ∑ i, u i = 0) :
    alternant (step n (n-1)) u = traceWave (-1) u * Weyl.delta u := by
  let z : Fin n := ⟨n-1,by omega⟩
  have he : step n (n-1) = fun i => spike (-1) z i + 1 := by
    funext i
    simp only [step,spike,z,Fin.ext_iff]
    split_ifs <;> omega
  rw [he,shift_alt _ 1 hu,← alternate_spikes,sum_eq_single z]
  · intro j _ hj
    have h₀ : j.val ≠ n-1 := fun e => hj (Fin.ext e)
    let a : Fin n := ⟨j.val+1,by omega⟩
    have hne : a ≠ j := by intro e; have h := congrArg Fin.val e; simp only [a] at h; omega
    apply vanish hne
    simp only [spike,hne,if_false,if_true,staircase,consecutive,a]
    omega
  · simp

theorem clear_extension (hn : 0 < n) (hu : ∑ i, u i = 0)
    {m : Fin n → ℤ} {f : Vec n → ℂ} (hf : Continuous f)
    (he : ∀ v, ∑ i, v i = 0 → alternant m v = f v * Weyl.delta v) :
    character u m = f u := by
  have hc : Continuous (fun v => chi hn m (point v)) :=
    (chi_smooth hn m).continuous.comp point_cont
  have ha := (shifted_limit u (staircase n)).eventually (eventually_ne_nhds (denominator_ne hu))
  rw [← chi_point hn hu]
  refine tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp (slide_limit u))
    ((hf.tendsto _).comp (slide_limit u)) ?_
  filter_upwards [ha,self_mem_nhdsWithin] with s hs hs'
  have hz : s ≠ 0 := hs'
  have hd : Weyl.delta (Weyl.slide u s) ≠ 0 := by
    rw [Weyl.delta,slide_det]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz)) hs
  apply mul_right_cancel₀ hd
  exact (chi_clear hn m (Weyl.slide_sum hn hu s)).trans (he _ (Weyl.slide_sum hn hu s))

theorem character_shift (hn : 0 < n) (m : Fin n → ℤ) (c : ℤ) (hu : ∑ i, u i = 0) :
    character u (fun i => m i + c) = character u m := by
  have hc : Continuous (fun v => chi hn m (point v)) :=
    (chi_smooth hn m).continuous.comp point_cont
  rw [← chi_point hn hu m]
  exact clear_extension hn hu hc fun v hv => (shift_alt m c hv).trans (chi_clear hn m hv).symm

theorem trace_cont (k : ℤ) : Continuous (traceWave (n := n) k) :=
  continuous_finsetSum _ (fun _ _ => by unfold Weyl.oscillation; fun_prop)

theorem first_character (hn : 0 < n) (hu : ∑ i, u i = 0) :
    character u (step n 1) = traceWave 1 u :=
  clear_extension hn hu (trace_cont _) fun v _ => first_alt hn v

theorem last_character (hn : 0 < n) (hu : ∑ i, u i = 0) :
    character u (step n (n-1)) = conj (traceWave 1 u) := by
  rw [clear_extension hn hu (trace_cont (-1)) (fun _ hv => last_alt hn hv)]
  simp only [traceWave,map_sum,osc_conj]

def cosine (u : Vec n) : ℝ := ∑ i, cos (2*π*u i)

theorem real_trace (u : Vec n) : (traceWave 1 u).re = cosine u := by
  rw [traceWave,Complex.re_sum,cosine]
  apply sum_congr rfl
  intro i _
  have h : Weyl.oscillation 1 (u i) = Complex.exp ((↑(2*π*u i):ℂ)*Complex.I) := by
    unfold Weyl.oscillation Weyl.freq
    congr 1
    push_cast
    ring
  rw [h,Complex.exp_ofReal_mul_I_re]

theorem step_dimension (hn : 0 < n) {k : ℕ} (hk : k=1 ∨ k=n-1) :
    dimension (step n k) = (n:ℂ) := by
  rw [← character_origin]
  rcases hk with rfl|rfl
  · rw [first_character hn (by simp)]
    simp [traceWave,Weyl.oscillation]
  rw [last_character hn (by simp)]
  simp [traceWave,Weyl.oscillation]

end
end HeatKernel.FirstFoot.CommonRay
