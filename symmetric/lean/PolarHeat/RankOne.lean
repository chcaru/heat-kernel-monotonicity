/-
All global forms for the compact rank-one data, including doubled roots.
-/
import PolarHeat.SignedWeights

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


variable {u : Fin 1 → V}

structure LineFamily (r s l : ℝ) (u : Fin 1 → V) (R : ι → Factor V) : Prop
    extends Chart (n := 0) r u where
  short : 0 < s
  long : 0 ≤ l
  rows : ∀ g : V → ℝ, Function.Even g →
    mass R g = s * g (rescale r (u 0)) + l * g ((2:ℝ) • rescale r (u 0))

namespace LineFamily
variable (h : LineFamily r s l u R)

open RootTest

include h

lemma check (hs : Simple R) {P : V → Prop} (hp : RootTest P) :
    (∀ k, P (R k).a) ↔ P (rescale r (u 0)) ∧ (0 < l → P ((2:ℝ) • rescale r (u 0))) := by
  rw [RootTest.check hs,h.rows _ hp.even,
    add_eq_zero_iff_of_nonneg (mul_nonneg h.short.le (ge _ _)) (mul_nonneg h.long (ge _ _)),
    times_zero h.long,mul_eq_zero,or_iff_right h.short.ne',zero_iff,zero_iff]

lemma bounds (p : CentralForm R L) :
    even u ≤ L ∧ L ≤ cube u ∧ (0 < l → cube u ≤ L) := by
  obtain ⟨ha,hb⟩ := (h.check p.toSimple (test_span L)).mp (coroot_le.mp p.lower)
  simp only [dual_short h.positive (h.size _),two_smul] at ha
  simp only [dual_double h.positive (h.size _)] at hb
  refine ⟨Submodule.span_le.mpr ?_,?_,?_⟩
  · rintro _ ⟨i,j,rfl⟩
    fin_cases i;fin_cases j;exact ha
  · intro z hz
    apply h.cube_of
    intro i
    fin_cases i
    exact ((h.check p.toSimple (test_upper L)).mp p.upper).1 z hz
  intro he
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  exact hb he

lemma box : PositiveForm R (cube u) := by
  refine PositiveForm.box (n := 0) _ r h.toSquare h.spans ⟨s,l,0,h.short.le,h.long,le_rfl,?_⟩
  intro g hg
  simp [h.rows _ hg]

lemma large (hl : l = 0) : PositiveForm R (even u) := by
  let w : Fin (0+1) → V := fun i => (2:ℝ) • u i
  have he : even u = cube w := by
    unfold even cube
    congr 1
    ext x
    constructor
    · rintro ⟨i,j,rfl⟩
      fin_cases i; fin_cases j
      exact ⟨0,two_smul ..⟩
    rintro ⟨i,rfl⟩
    exact ⟨i,i,two_smul ..⟩
  rw [he]
  have hn (i) : ‖w i‖^2 = 4*r := by
    rw [show w i = _ from rfl,norm_smul,mul_pow,h.size,Real.norm_of_nonneg two_pos.le]
    ring
  have hp := h.positive
  have hf : Square w (4*r) := by
    refine ⟨⟨fun i => by rw [hn];positivity,?_⟩,hn⟩
    intro i j hij
    fin_cases i;fin_cases j
    exact (hij rfl).elim
  have hs : space w = ⊤ := by
    apply top_unique
    rw [← h.spans]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    convert! (space w).smul_mem (1/2:ℝ) (space_mem w i) using 1
    unfold w;module
  refine PositiveForm.box _ _ hf hs ⟨0,s,0,le_rfl,h.short.le,le_rfl,?_⟩
  intro g hg
  have ht : (2:ℝ) • rescale (4*r) (w 0) = rescale r (u 0) := by
    unfold rescale w; module
  simp [h.rows _ hg,hl,ht]

theorem positive_form (p : CentralForm R L) : PositiveForm R L := by
  obtain ⟨he,hu,hd⟩ := h.bounds p
  by_cases ht : 0 < l
  · rw [le_antisymm hu (hd ht)];exact h.box
  rcases integral_options he hu with hL|hL <;> rw [hL]
  · exact h.large ((le_of_not_gt ht).antisymm h.long)
  exact h.box

end LineFamily
end
end PolarHeat.ClassicalType
