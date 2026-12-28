/-
Taylor division in the amplitude variable and the signed time factor.
-/
import ClassicalGroups.SplitVariables

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {g : ℝ → ℝ} {f : Plane → ℝ}

theorem drop_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (drop g) :=
  quotient_smooth _ contDiff_id hg

theorem drop_origin (_hg : ContDiff ℝ ∞ g) : drop g 0 = deriv g 0 := by
  rw [drop,quotient_zero _ (show id (0:ℝ) = 0 from rfl)]
  simp [D]

theorem drop_rule (hg : ContDiff ℝ ∞ g) (hz : g 0 = 0) (x : ℝ) : x*drop g x = g x := by
  simpa [drop,hz] using quotient_rule 1 id hg x

theorem drop_second (hg : ContDiff ℝ ∞ g) (hz : g 0 = 0) :
    2*drop (drop g) 0 = iteratedDeriv 2 g 0 := by
  rw [drop_origin (drop_smooth hg)]
  have hh := (contDiff_infty.mp (drop_smooth hg) 2).contDiffAt (x := 0)
  conv_rhs =>
    rw [show g = fun x => id x * drop g x from (funext (drop_rule hg hz)).symm,
      iteratedDeriv_fun_mul (by fun_prop) hh]
  norm_num [sum_range_succ,Nat.choose,iteratedDeriv_id]

theorem U_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (U f) :=
  (quotient_smooth baseT contDiff_fst hf).neg

theorem U_pos (h : D baseT f 0 < 0) : 0 < U f 0 := by
  rw [U,Pi.neg_apply,quotient_zero _ (show (0:Plane).1 = 0 from rfl)]
  exact neg_pos.mpr h

def shape (a : Bool) (x : ℝ) := if a then -x^2 else x

structure Model (f : Plane → ℝ) (a : Bool) where
  u : Plane → ℝ
  v : Plane → ℝ
  hu : 0 < u 0
  hv : 0 < v 0
  du : ContDiffAt ℝ ∞ u 0
  dv : ContDiffAt ℝ ∞ v 0
  eq : ∀ᶠ p in 𝓝 (0:Plane), f p = u p * (shape a (p.2*v p) - p.1)

def modelOne (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0) (ht : D baseT f 0 < 0)
    (hr : 0 < D baseR f 0) : Model f false := by
  let V := fun p : Plane => drop (row f) p.2
  have hv : 0 < V 0 := by
    change 0 < drop (row f) 0
    rw [drop_origin (row_smooth hf),row_first hf]
    exact hr
  have hu := U_pos ht
  have hs := U_smooth hf
  refine ⟨U f,fun p => V p/U f p,hu,div_pos hv hu,hs.contDiffAt,
    ((drop_smooth (row_smooth hf)).comp contDiff_snd).contDiffAt.div hs.contDiffAt hu.ne',?_⟩
  filter_upwards [hs.continuous.continuousAt.eventually_ne hu.ne'] with p hp
  obtain ⟨s,r⟩ := p
  have he : row f 0 = 0 := hz
  simp only [shape,V,Bool.false_eq_true,if_false]
  rw [separate hf,← drop_rule (row_smooth hf) he]
  field_simp


def modelTwo (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0) (ht : D baseT f 0 < 0)
    (hr : D baseR f 0 = 0) (hrr : D baseR (D baseR f) 0 < 0) : Model f true := by
  have hh := row_smooth hf
  have he : row f 0 = 0 := hz
  have hd : drop (row f) 0 = 0 := by rw [drop_origin hh,row_first hf,hr]
  let V := fun p : Plane => -drop (drop (row f)) p.2 / U f p
  have hu := U_pos ht
  have hs := U_smooth hf
  have hv : 0 < V 0 := by
    refine div_pos (neg_pos.mpr ?_) hu
    change drop (drop (row f)) 0 < 0
    linarith [drop_second hh he,row_second hf]
  have hx : ContDiffAt ℝ ∞ V 0 := (((drop_smooth (drop_smooth hh)).comp
    contDiff_snd).contDiffAt.neg).div hs.contDiffAt hu.ne'
  refine ⟨U f,fun p => √(V p),hu,Real.sqrt_pos_of_pos hv,hs.contDiffAt,hx.sqrt hv.ne',?_⟩
  filter_upwards [hs.continuous.continuousAt.eventually_ne hu.ne',
    hx.continuousAt.eventually (lt_mem_nhds hv)] with p hp hp'
  simp only [shape,if_true,mul_pow,Real.sq_sqrt (show 0 ≤ V p from le_of_lt hp')]
  obtain ⟨s,r⟩ := p
  simp only [V]
  rw [separate hf,← drop_rule hh he,← drop_rule (drop_smooth hh) hd]
  field_simp


def Turning.model {F : Family n} (h : Turning F) {S : Finset (Fin n)}
    (hc : Cut S i j) (hs : 2*S.card ≤ n) :
    Model (slice F S i j) (decide (2*S.card = n)) := by
  have hn : 3 ≤ n := by have := h.hn;omega
  have hz : slice F S i j 0 = 0 := by simp [slice,path,h.zero i j hc.ne]
  have hd : D baseT (slice F S i j) 0 < 0 := by rw [slice_T];exact h.crossing _ _ hc.ne
  by_cases he : 2*S.card = n
  · simp only [he,decide_true]
    apply modelTwo (slice_smooth F _ _ _) hz hd
    · rw [slice_R,show path S 0 = 0 by simp [path]]
      exact F.step_flat hn hc he
    rw [slice_RR]
    exact h.balanced hc he
  simp only [decide_eq_false he]
  apply modelOne (slice_smooth F _ _ _) hz hd
  rw [slice_R,show path S 0 = 0 by simp [path]]
  exact F.step_pos hn hc (lt_of_le_of_ne hs he) (h.cubic _ _ hc.ne)
end
end HeatKernel.FirstFoot.Branches
