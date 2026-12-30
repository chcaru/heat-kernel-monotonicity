/-
Record where the early orders vanish and track the time powers in the residual.
-/
import PolarHeat.CutoffBounds

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

variable {χ : E → ℝ} {n : ℕ}

variable {U : Set E} {A B F : ℝ → E → ℝ} {j : ℕ} {Z : E → E}

/-- Orders of the two contributions to the heat error. The first amplitude
vanishes in a neighborhood of the origin. The second carries a high time
power. Both have the same explicit loss under spatial differentiation. -/
def ErrorForm (U : Set E) (χ : E → ℝ) (n j : ℕ) (F : ℝ → E → ℝ) : Prop :=
  (∀ s y, y ∉ tsupport χ → F s y = 0) ∧
  ∃ A B : ℝ → E → ℝ,
    (∀ s, ∀ y ∈ U, ContDiffAt ℝ ∞ (Function.uncurry A) (s,y)) ∧
    (∀ s, ∀ y ∈ U, ContDiffAt ℝ ∞ (Function.uncurry B) (s,y)) ∧
    (∀ᶠ y in 𝓝 (0:E), ∀ s, A s y = 0) ∧
    ∀ s : ℝ, 0 < s → ∀ y ∈ U,
      F s y = leader s y / s^j * (A s y + s^n * B s y)

lemma defect_form (h : Normalized g) (c : Truncation χ) (n : ℕ) (U : Set E) :
    ErrorForm U χ (n+1) 1 (defectTerm g χ n) := by
  refine ⟨fun _ _ hy => (cutoff_off (notMem_tsupport_iff_eventuallyEq.mp hy)).2,
    fringe g χ n,fun _ y => -(χ y * delta g (coeff g n) y),
    fun _ _ _ => (h.fringe_smooth c.smooth n).contDiffAt,?_,?_,?_⟩
  · exact fun _ _ _ => ((c.smooth.mul (h.laplace_smooth (h.coeff_smooth n))).neg.comp
      contDiff_snd).contDiffAt
  · filter_upwards [c.near.eventuallyEq_nhds] with y hy s using fringe_vanish hy
  intro s hs y _
  rw [defectTerm,pow_one,pow_succ]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
lemma amplitude_slice (h : ContDiffAt ℝ ∞ (Function.uncurry A) (t,x)) :
    ContDiffAt ℝ ∞ (A t) x :=
  h.comp (f := fun y => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id)

omit [FiniteDimensional ℝ E] in
lemma ErrorForm.smooth (h : ErrorForm U χ n j F) (hu : IsOpen U)
    (ht : 0 < t) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (Function.uncurry F) (t,x) := by
  obtain ⟨_,A,B,ha,hb,_,he⟩ := h
  have hh := ((leader_smooth ht x).div (contDiffAt_fst.pow j) (pow_ne_zero _ ht.ne')).mul
    ((ha t x hx).add ((contDiffAt_fst.pow n).mul (hb t x hx)))
  apply hh.congr_of_eventuallyEq
  filter_upwards [prod_mem_nhds (lt_mem_nhds ht) (hu.mem_nhds hx)] with p hp
  exact he p.1 hp.1 p.2 hp.2
end
end PolarHeat.Geometry
