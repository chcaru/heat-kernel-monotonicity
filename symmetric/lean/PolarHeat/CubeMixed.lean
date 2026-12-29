/-
Regularity and all mixed signs for arbitrary rank in the cube chamber.
-/
import PolarHeat.CubeList
import PolarHeat.TrigDrops

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {n : ℕ} {f : Fin (n+1) → V} {x : V} {r : ℝ} {w : Mirror V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


variable {d : Fin (n+1) → V}

lemma CubeList.zero (h : CubeList R d) {g : V → ℝ} (hg : Function.Even g)
    (h1 : ∀ i, g (d i) = 0) (h2 : ∀ i, g ((2:ℝ) • d i) = 0)
    (hp : ∀ i j, i < j → pair g (d i) (d j) = 0) : mass R g = 0 := by
  obtain ⟨a,b,c,-,-,-,he⟩ := h.data
  have e (i j) : (if i = j then 0 else pair g (d i) (d j)) = 0 := by
    rcases lt_trichotomy i j with h|h|h
    · rw [if_neg h.ne,hp i j h]
    · rw [if_pos h]
    rw [if_neg h.ne',pair_swap hg,hp _ _ h]
  simp [he _ hg,h1,h2,e]

lemma CubeList.good (h : CubeList R d) {g : V → ℝ} (hg : Function.Even g)
    (h1 : ∀ i, g (d i) = 0) (h2 : ∀ i, g ((2:ℝ) • d i) = 0)
    (hp : ∀ i j, i < j → 0 ≤ pair g (d i) (d j)) : 0 ≤ mass R g := by
  obtain ⟨a,b,c,-,-,hc,he⟩ := h.data
  simp only [he _ hg,h1,h2,sum_const_zero,mul_zero,zero_add]
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
  rcases lt_trichotomy i j with h|h|h
  · rw [if_neg h.ne]
    exact hp _ _ h
  · rw [if_pos h]
  rw [if_neg h.ne',pair_swap hg]
  exact hp _ _ h

lemma CubeList.free (h : CubeList R (rescale r ∘ f)) (hf : Square f r)
    (hx : InteriorPoint (panels f) x) : mass R (bad x) = 0 := by
  obtain ⟨ha,hb⟩ := hf.interior hx
  apply h.zero (bad_even _)
  · exact fun i => bad_zero (hb i).1 ((hb i).2.trans (by norm_num))
  · intro i
    apply bad_zero <;> rw [Function.comp_apply,real_inner_smul_left] <;>
      linarith [(hb i).1,(hb i).2]
  intro i j hij
  have he : ⟪rescale r (f j),x⟫ < ⟪rescale r (f i),x⟫ := ha hij
  unfold pair
  simp only [Function.comp_apply]
  rw [bad_zero (a := _ - _) (by rw [inner_sub_left];linarith)
    (by rw [inner_sub_left]; linarith [(hb i).2,(hb j).1]),zero_add]
  apply bad_zero <;> rw [inner_add_left] <;> linarith [(hb i).1,(hb i).2,(hb j).1,(hb j).2]


lemma CubeList.mixed (h : CubeList R (rescale r ∘ f)) (hf : Square f r)
    (hx : InteriorPoint (panels f) x) (p q) (hpq : p ≠ q) :
    0 ≤ mass R (mixedTest x (f p) (f q)) := by
  obtain ⟨ha,hb⟩ := hf.interior hx
  apply h.good (mixed_even _ _ _)
  · intro i
    by_cases e : i = p
    · simp [mixedTest,hf.dual,e,hpq]
    simp [mixedTest,hf.dual,e]
  · intro i
    by_cases e : i = p
    · simp [mixedTest,hf.dual,e,hpq,real_inner_smul_left]
    simp [mixedTest,hf.dual,e,real_inner_smul_left]
  intro i j hij
  have he : ⟪rescale r (f j),x⟫ < ⟪rescale r (f i),x⟫ := ha hij
  have hd := diff_nonneg (hb j).1.le he (hb i).2.le
  rw [symDiff] at hd
  simp only [Function.comp_apply,pair,mixedTest,inner_sub_left,inner_add_left,hf.dual]
  by_cases e : i = p
  · subst p
    by_cases e : j = q
    · subst q
      simpa [hij.ne,hij.ne',sub_eq_add_neg] using hd
    simp [e,hpq]
  by_cases h' : j = p
  · subst p
    by_cases e' : i = q
    · subst q
      simpa [hij.ne,hij.ne',sub_eq_add_neg] using hd
    simp [e',hpq]
  simp [e,h']

theorem CubeList.tests (h : CubeList R (rescale r ∘ f)) (hf : Square f r)
    (hs : space f = ⊤) : PanelTests f (cube f) R :=
  ⟨hf.hf,hs,fun _ => hf.alone,fun _ => hf.allowed,fun _ hw => h.invariant ((hf.signed hw).dual r),
   fun _ => h.free hf,fun _ => h.mixed hf⟩

open MeasureTheory

theorem cube_order [FiniteDimensional ℝ V] {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {μ : Measure X} {M : LocalFlats X (cube f)}
    {K : ℝ → X → X → ℝ} {G : ℝ → V → ℝ} {t : ℝ}
    (p : SpectralSpace M μ K G) (h : PolarData (cube f) R G)
    (hf : Square f r) (hs : space f = ⊤) (hr : CubeList R (rescale r ∘ f)) (ht : 0 < t) :
    StrictlyDecreases (K t) := h.order p (hr.tests hf hs) ht
end
end PolarHeat.PDE
