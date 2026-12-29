/-
An obstruction to balance which uses no classification of Dynkin
diagrams. Complete a simplex in all possible ways and pair the
centroid equation with one of its completions.
-/
import PolarHeat.Balance

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L : Submodule ℤ V} {r : ℝ} {s E : Finset V} {x y : V}

lemma Extends.orthogonal (B : Balanced L) (m : Minimum L r) (h : Clique L r s)
    (hn : 1 < s.card) (hx : Extends L r s x) (hy : Extends L r s y)
    (hne : x ≠ y) (hnr : ⟪x, y⟫ ≠ r) : ⟪x, y⟫ = 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hn
  rcases m.inner_cases B.triangle hx.1 hy.1 with e | e | e | e | e
  · exact (hne e).elim
  · have ea := hx.2 _ ha
    rw [e, inner_neg_right, hy.2 _ ha] at ea
    linarith [m.pos]
  · exact (hnr e).elim
  · have hu : x + y ∈ Roots L r := by
      refine ⟨L.add_mem hx.1.1 hy.1.1, ?_⟩
      rw [norm_add_sq_real, hx.1.2, hy.1.2, e]
      ring
    have he (v) (hv : v ∈ s) : v = x + y := by
      by_contra hv'
      have hl := m.upper (h.vertex v hv) hu hv'
      rw [inner_add_right, hx.2 _ hv, hy.2 _ hv] at hl
      linarith [m.pos]
    exact (hab ((he a ha).trans (he b hb).symm)).elim
  · exact e

lemma ext_finset [FiniteDimensional ℝ V] [DiscreteTopology L] (m : Minimum L r)
    (s : Finset V) : ∃ E : Finset V, ∀ z, z ∈ E ↔ Extends L r s z := by
  classical
  exact ⟨m.finite.toFinset.filter (fun z => ∀ v ∈ s, ⟪v, z⟫ = r),
    fun z => by simp [Extends]⟩

lemma Balanced.card_identity (B : Balanced L) (m : Minimum L r) (h : Clique L r s)
    (hE : ∀ z, z ∈ E ↔ Extends L r s z) (hx : x ∈ E)
    (ho : ∀ z ∈ E, z ≠ x → ⟪z, x⟫ = 0) :
    E.card * s.card = 2 * (s.card + 1) := by
  have e := B.extensions m h hE
  have he := congrArg (fun z => ⟪z, x⟫) e
  have ex := (hE x).mp hx
  simp only [real_inner_smul_left, sum_inner] at he
  rw [sum_eq_single_of_mem x hx ho, real_inner_self_eq_norm_sq, ex.1.2] at he
  have eq := center_inner s x
  rw [sum_eq_card_nsmul ex.2, nsmul_eq_mul] at eq
  have heck : (E.card : ℝ) * s.card = 2 * (s.card + 1 : ℝ) := by
    apply mul_right_cancel₀ m.pos.ne'
    linear_combination ((s.card : ℝ) + 1) * he - (E.card : ℝ) * eq
  exact_mod_cast heck

lemma Balanced.complete_card (B : Balanced L) (m : Minimum L r) (h : Clique L r s)
    (hn : 1 < s.card) (hE : ∀ z, z ∈ E ↔ Extends L r s z) (hx : x ∈ E)
    (hmax : ∀ z ∈ E, z ≠ x → ⟪z, x⟫ ≠ r) : s.card = 2 ∧ E.card = 3 := by
  have e := B.card_identity m h hE hx (fun z hz hne =>
    Extends.orthogonal B m h hn ((hE z).mp hz) ((hE x).mp hx) hne (hmax z hz hne))
  have hg : 2 < E.card := by
    by_contra! hf
    have := Nat.mul_le_mul_right s.card hf
    omega
  have hle : 3 * s.card ≤ E.card * s.card := Nat.mul_le_mul_right _ hg
  have he : s.card = 2 := by omega
  rw [he] at e
  exact ⟨he, by omega⟩


/-- No four shortest vectors can share the required mutual angles. -/
theorem Balanced.no_four [FiniteDimensional ℝ V] [DiscreteTopology L]
    (B : Balanced L) (m : Minimum L r) (h : Clique L r s) : s.card ≤ 3 := by
  classical
  let F := m.finite.toFinset.powerset.filter (Clique L r)
  have hF (t : Finset V) : t ∈ F ↔ Clique L r t := by
    simp only [F, mem_filter, mem_powerset, and_iff_right_iff_imp]
    exact fun ht v hv => m.finite.mem_toFinset.mpr (ht.vertex v hv)
  obtain ⟨u, hu, hum⟩ := F.exists_max_image card ⟨s, (hF s).mpr h⟩
  have hs := hum s ((hF s).mpr h)
  change s.card ≤ u.card at hs
  by_contra! hb
  obtain ⟨x, hx⟩ : u.Nonempty := card_pos.mp (by omega)
  let t := u.erase x
  have hn : 1 < t.card := by
    simp only [t, card_erase_of_mem hx]
    omega
  have g := (hF u).mp hu
  have ht : Clique L r t :=
    ⟨fun a ha => g.vertex a (mem_of_mem_erase ha),
      fun a ha b hb => g.gram a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩
  obtain ⟨E, hE⟩ := ext_finset m t
  have hxe : x ∈ E := (hE x).mpr ⟨g.vertex _ hx, fun v hv =>
    g.gram v (mem_of_mem_erase hv) x hx (mem_erase.mp hv).1⟩
  have hm (z) (hz : z ∈ E) (_hnz : z ≠ x) (he : ⟪z, x⟫ = r) : False := by
    have hez := (hE z).mp hz
    have hu' : Extends L r u z := by
      refine ⟨hez.1, fun v hv => ?_⟩
      by_cases ev : v = x
      · rw [ev, real_inner_comm, he]
      exact hez.2 _ (mem_erase.mpr ⟨ev, hv⟩)
    have H := hum _ ((hF _).mpr (g.insert hu'))
    rw [card_insert_of_notMem (Extends.not_mem m hu')] at H
    omega
  have he := (B.complete_card m ht hn hE hxe hm).1
  rw [show t = u.erase x from rfl, card_erase_of_mem hx] at he
  omega
end
end PolarHeat
