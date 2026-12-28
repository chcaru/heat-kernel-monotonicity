/-
A smoothly varying small perturbation of the identity is uniformly reversible near a compact set.
-/
import ClassicalGroups.UniformInverse
import Mathlib.Analysis.Normed.Operator.Banach

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


theorem tube {V : Type*} [TopologicalSpace V] {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {v : V} {p : V × X → Prop} (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 (v,x), p y) :
    ∀ᶠ u in 𝓝 v, ∀ x ∈ K, p (u,x) := by
  have sub : ({v} : Set V) ×ˢ K ⊆ interior {z | p z} := by
    rintro ⟨y,x⟩ ⟨(rfl : y = v),hx⟩
    exact mem_interior_iff_mem_nhds.mpr (h _ hx)
  obtain ⟨U,W,hu,_,ku,kw,huw⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  filter_upwards [hu.mem_nhds (ku (mem_singleton v))] with u hu' x hx
  exact interior_subset (huw (a := (u,x)) ⟨hu',kw hx⟩)

variable {K : Set V} {f : ℝ × V → V}

theorem shear {x : V} (hs : ContDiffAt ℝ ∞ f (0,x)) (he : ∀ y, f (0,y) = y) :
    IsUnit (fderiv ℝ (fun z => (z.1,f z)) (0,x)) := by
  letI := FiniteDimensional.complete ℝ V
  have hd := hasFDerivAt_fst.prodMk (hs.differentiableAt (by simp)).hasFDerivAt
  have hj : HasFDerivAt (fun y : V => ((0:ℝ),y)) (ContinuousLinearMap.inr ℝ ℝ V) x := by
    simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const (0:ℝ) x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x)
  let L := (ContinuousLinearMap.fst ℝ ℝ V).prod (fderiv ℝ f (0,x))
  have hL (y : V) : L (0,y) = (0,y) := by
    have h := hd.comp x hj
    simp only [Function.comp_def,he] at h
    exact DFunLike.congr_fun (h.unique hj) y
  rw [hd.fderiv,ContinuousLinearMap.isUnit_iff_bijective]
  have inj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    rintro ⟨a,b⟩ (h : L (a,b) = 0)
    have : a = 0 := congrArg Prod.fst h
    subst a
    rw [hL] at h
    exact h
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩


theorem reverse_near (hk : IsCompact K) (hs : ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ f z)
    (he : ∀ y, f (0,y) = y) :
    ∃ g : ℝ × V → V, ∀ x ∈ K, (∀ᶠ z in 𝓝 ((0:ℝ),x), g (z.1, f z) = z.2) ∧
      (∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ g z ∧ f (z.1,g z) = z.2) := by
  let F := fun z : ℝ × V => (z.1, f z)
  let U := ({(0:ℝ)} : Set ℝ) ×ˢ K
  have hid : EqOn F id U := by
    rintro ⟨b,x⟩ ⟨(rfl : b = 0),_⟩
    simp [F,he]
  have hi : InjOn F U := fun _ ha _ hb h => (hid ha).symm.trans (h.trans (hid hb))
  have h : ∀ y ∈ U, (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ F z) ∧ IsUnit (fderiv ℝ F y) := by
    rintro ⟨b,x⟩ ⟨(rfl : b = 0),hx⟩
    exact ⟨(hs x hx).mono fun _ hz => contDiffAt_fst.prodMk hz,shear (hs x hx).self_of_nhds he⟩
  obtain ⟨G,hG⟩ := uniform_inverse (isCompact_singleton.prod hk) hi h
  refine ⟨fun z => (G z).2,fun x hx => ?_⟩
  have hy : ((0:ℝ),x) ∈ U := ⟨rfl,hx⟩
  obtain ⟨hl,hr⟩ := hG _ hy
  rw [hid hy,id_eq] at hr
  refine ⟨hl.mono fun _ h => congrArg Prod.snd h,?_⟩
  filter_upwards [hr] with z hz
  have h1 : (G z).1 = z.1 := by have q := congrArg Prod.fst hz.2; exact q
  exact ⟨hz.1.snd,by rw [← h1]; exact congrArg Prod.snd hz.2⟩
end
end HeatKernel.ClassicalGroups.Matching
