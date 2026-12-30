/-
Uniform positivity of the corrected pulse and compact coefficient bounds with a moving pole.
-/
import PolarHeat.FaceAnnulus

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

namespace LocalData
variable (m : LocalData R G q d)

def annS (u s : ℝ) (x : V) :=
  D (0,(1,(0:V))) (fun p : ℝ × ℝ × V => m.ann p.1 p.2.1 p.2.2) (u,s,x)

def restS (s : ℝ) (x : V) := D clock (m.a.rest d) (s,x)

lemma annS_deriv (u s : ℝ) (x : V) :
    HasDerivAt (fun v => m.ann u v x) (m.annS u s x) s := by
  have hg : HasDerivAt (fun v => (u,v,x)) (0,1,(0:V)) s :=
    (hasDerivAt_const s u).prodMk ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  have hh := (m.ann_reg.differentiable (by simp) (u,s,x)).hasFDerivAt
  exact hh.comp_hasDerivAt s hg

lemma part_err (u s : ℝ) (x : V) :
    part (m.err u) s x = m.annS u s x / u - u^2 * m.χ x * m.restS s x :=
  (((m.annS_deriv u s x).div_const u).fun_sub
    ((slice_time m.tail s x).const_mul (u^2 * m.χ x))).deriv

lemma annS_local (hx : m.χ =ᶠ[𝓝 x] fun _ => t) (u s : ℝ) : m.annS u s x = 0 := by
  rw [← (m.annS_deriv u s x).deriv,show (fun y => m.ann u y x) = (fun _ => 0) from
    funext (m.ann_local hx u)]
  simp

structure Bounds (M u s : ℝ) (x : V) : Prop where
  poly : 1/2 ≤ m.a.B d u s x
  ann : |m.ann u s x| ≤ M
  annS : |m.annS u s x| ≤ M
  rest : |m.a.rest d (s,x)| ≤ M
  restS : |m.restS s x| ≤ M
  shift : |⟪x-s • d,d⟫/2| ≤ M
  pole : |⟪q+s • d,d⟫/2| ≤ M

set_option maxHeartbeats 600000 in
lemma budget :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ p in atStart (0:ℝ), ∀ u, 0 < u → u ≤ p.1 →
      ∀ x ∈ tsupport m.χ, m.Bounds M u p.2 x := by
  let A (p : ℝ × ℝ × V) := |m.ann p.1 p.2.1 p.2.2| + |m.annS p.1 p.2.1 p.2.2| +
    |m.a.rest d p.2| + |m.restS p.2.1 p.2.2| + |⟪p.2.2-p.2.1 • d,d⟫/2| +
    |⟪q+p.2.1 • d,d⟫/2|
  have ha : Continuous A := by
    have h := m.ann_reg.continuous
    have k := (smoothD m.ann_reg (0,1,(0:V))).continuous
    have r := m.tail.continuous
    have l := (smoothD m.tail clock).continuous
    exact ((((h.abs.add k.abs).add (r.comp continuous_snd).abs).add
      (l.comp continuous_snd).abs).add (by fun_prop)).add (by fun_prop)
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod m.cut.compact.isCompact)).exists_bound_of_continuousOn
    ha.continuousOn
  let H := fun p : (ℝ × ℝ) × V => m.a.B d p.1.1 p.1.2 p.2
  have hc : Continuous H := m.poly.continuous.comp (show Continuous (fun p : (ℝ × ℝ) × V => (p.1.1,p.1.2,p.2)) by fun_prop)
  obtain ⟨U,Z,hU,_,hz,hz',hs⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ((0:ℝ),(0:ℝ)))) m.cut.compact.isCompact
    (isOpen_lt (continuous_const (y := (1/2:ℝ))) hc)
    (by rintro ⟨p,x⟩ ⟨hp,_⟩; change p = _ at hp; subst p; norm_num [H,Gauge.B])
  obtain ⟨T,hT,S,hS,hTS⟩ := mem_prod_iff.mp
    (show U ∈ 𝓝 (0:ℝ) ×ˢ 𝓝 (0:ℝ) by rw [← nhds_prod_eq]; exact hU.mem_nhds (hz rfl))
  have ht := Face.Patch.small_interval (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ T from mem_nhdsWithin_of_mem_nhds hT)
  refine ⟨|M|+1,by simp,?_⟩
  filter_upwards [tendsto_fst.eventually ht,tendsto_snd.eventually hS,
    atStart_zero.eventually (prod_mem_nhds (ge_mem_nhds zero_lt_one)
      (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one))] with p hu hs' hp u hu' hu'' x hx
  have hb : A (u,p.2,x) ≤ |M|+1 := by
    have h' := hM (u,p.2,x) ⟨⟨hu'.le,hu''.trans hp.1⟩,hp.2,hx⟩
    exact (le_abs_self _).trans (h'.trans ((le_abs_self _).trans (by simp)))
  dsimp [A] at hb
  refine ⟨le_of_lt (hs (a := ((u,p.2),x)) ⟨hTS ⟨hu u hu' hu'',hs'⟩,hz' hx⟩),
    ?_,?_,?_,?_,?_,?_⟩ <;> linarith [abs_nonneg (m.ann u p.2 x),abs_nonneg (m.annS u p.2 x),
    abs_nonneg (m.a.rest d (p.2,x)),abs_nonneg (m.restS p.2 x),
    abs_nonneg (⟪x-p.2 • d,d⟫/2),abs_nonneg (⟪q+p.2 • d,d⟫/2)]
end LocalData
end
end PolarHeat.Stratum
