/-
Lift a full chart and glue two pointed sections across a connected overlap.
-/
import PolarHeat.CoverSection

open Filter Topology Set Function
open scoped Topology

namespace PolarHeat.PolarQuotient
noncomputable section

variable {E X Y I : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

/-- A local section of a map on a specified open set, through a prescribed lift. -/
def SectionOn (U : Set X) (p : Y → X) (y : Y) :=
  ∃ f : X → Y, ContinuousOn f U ∧ (∀ x ∈ U, p (f x) = x) ∧ f (p y) = y

variable {p : Y → X} {U V : Set X}

theorem chart_section [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (e : OpenPartialHomeomorph X E) (ht : e.target = univ)
    (hp : IsCoveringMap p) {y : Y} (hy : p y ∈ e.source) : SectionOn e.source p y := by
  have hc : Continuous e.symm := continuousOn_univ.mp (ht ▸ e.continuousOn_symm)
  obtain ⟨g,⟨ha,hg⟩,_⟩ := hp.existsUnique_continuousMap_lifts ⟨e.symm,hc⟩ (e (p y)) y
    (e.left_inv hy).symm
  exact ⟨g ∘ e,g.continuous.comp_continuousOn e.continuousOn,
    fun x hx => (congrFun hg (e x)).trans (e.left_inv hx),ha⟩

lemma glue_section (ho : IsOpen U) (hv : IsOpen V) (hc : ∀ x, x ∈ U ∨ x ∈ V)
    (hi : IsConnected (U ∩ V)) (hp : IsCoveringMap p) {y : Y}
    (hy : p y ∈ U) (hu : SectionOn U p y)
    (hk : ∀ z, p z ∈ V → SectionOn V p z) :
    ∃ f : X → Y, Continuous f ∧ p ∘ f = id ∧ f (p y) = y := by
  classical
  obtain ⟨x,hx,hx'⟩ := hi.nonempty
  obtain ⟨f,hf,he,ha⟩ := hu
  obtain ⟨g,hg,hd,hm⟩ := hk (f x) ((he _ hx).symm ▸ hx')
  rw [he _ hx] at hm
  have hh : EqOn g f (U ∩ V) := hp.eqOn_of_comp_eqOn hi.isPreconnected
    (hg.mono inter_subset_right) (hf.mono inter_subset_left)
    (fun z hz => (hd _ hz.2).trans (he _ hz.1).symm) ⟨hx,hx'⟩ hm
  let F := U.piecewise f g
  have gu : EqOn f F U := fun _ h => (piecewise_eq_of_mem _ _ _ h).symm
  have gv : EqOn g F V := by
    intro z hz
    by_cases hu : z ∈ U
    · exact (hh ⟨hu,hz⟩).trans (gu hu)
    exact (piecewise_eq_of_notMem _ _ _ hu).symm
  refine ⟨F,continuous_iff_continuousAt.mpr fun z => ?_,funext fun z => ?_,(gu hy).symm.trans ha⟩
  · rcases hc z with hz|hz
    · exact (hf.congr gu.symm).continuousAt (ho.mem_nhds hz)
    exact (hg.congr gv.symm).continuousAt (hv.mem_nhds hz)
  rcases hc z with hz|hz
  · exact (congrArg p (gu hz).symm).trans (he _ hz)
  exact (congrArg p (gv hz).symm).trans (hd _ hz)
end
end PolarHeat.PolarQuotient
