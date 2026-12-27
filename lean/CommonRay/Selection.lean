/-
Use the winding inequality at finite times and the leading pair of
characters at infinity. Apply compactness twice, first to select an
edge point, then to obtain one terminal interval for the whole family.
-/
import CommonRay.Limit
import FirstFoot

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

variable {d : ℕ} {a : ℝ}

theorem finite_edge (hd : 2 ≤ d) (ha : 0 < a) {t : ℝ} (hat : a ≤ t) :
    edge d a (index hat) (projection d) < 0 := by
  obtain ⟨hp,hl⟩ := projection_bounds hd
  have ht := ha.trans_le hat
  have hT : 0 < π^2/t := by positivity
  obtain ⟨C,hC,B,h⟩ := finite_agrees d ha hat hT
  rw [at_edge ha hT h hp (by linarith)]
  apply mul_neg_of_pos_of_neg hC
  have hn := profile_negative (n := d+2) (by omega) hT
  rw [show d+2-1 = d+1 by omega] at hn
  exact hn

theorem strict_edge (hd : 2 ≤ d) (ha : 0 < a) (q : Time) :
    edge d a q (projection d) < 0 := by
  rcases either a q with rfl|⟨_,hat,rfl⟩
  · exact infinity_edge hd ha
  exact finite_edge hd ha hat

theorem uniform_lower {F : Time × ℝ → ℝ} {x : ℝ} (hc : Continuous F)
    (hx : ∀ q, 0 < F (q,x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ q, c < F (q,y) := by
  have hk : IsCompact (Set.univ : Set Time) := isCompact_univ
  have hn : (Set.univ : Set Time).Nonempty := ⟨limitTime,Set.mem_univ _⟩
  have hF : Continuous fun q => F (q,x) :=
    hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨p,_,hp⟩ := hk.exists_isMinOn hn hF.continuousOn
  let c := F (p,x)/2
  have hh : ∀ q, c < F (q,x) :=
    fun q => (half_lt_self (hx p)).trans_le (hp (Set.mem_univ q))
  have ho : IsOpen (F ⁻¹' Set.Ioi c) := isOpen_Ioi.preimage hc
  have hsub : Set.univ ×ˢ {x} ⊆ F ⁻¹' Set.Ioi c := by
    rintro ⟨q,y⟩ ⟨_,hy⟩
    change y = x at hy
    exact hy.symm ▸ hh q
  obtain ⟨u,v,_,hv,hu,hx',hh'⟩ := generalized_tube_lemma hk isCompact_singleton ho hsub
  refine ⟨c,half_pos (hx p),?_⟩
  filter_upwards [hv.mem_nhds (hx' (Set.mem_singleton x))] with y hy
  exact fun q => hh' (show (q,y) ∈ u ×ˢ v from ⟨hu (Set.mem_univ _),hy⟩)

theorem select_endpoint (hd : 2 ≤ d) (ha : 0 < a) :
    ∀ᶠ y in 𝓝[<] (projection d), 0 < y ∧ y < 1 ∧
      ∀ q, 0 < radial d a q y 1 := by
  obtain ⟨hp,hl⟩ := projection_bounds hd
  have hc : Continuous (fun z : Time × ℝ => -edge d a z.1 z.2) := (edge_cont d ha).neg
  obtain ⟨c,hc',hs⟩ := uniform_lower (x := projection d) hc (fun q => neg_pos.mpr
    (strict_edge hd ha q))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT hp] with y hy hy'
  have hu : y < 1 := hy'.2.trans (by linarith)
  refine ⟨hy'.1,hu,fun q => ?_⟩
  rw [radial_identity d ha q hy'.1 hu]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hy'.2) (neg_pos.mp (hc'.trans (hy q)))

theorem select_interval (hd : 2 ≤ d) (ha : 0 < a) :
    ∃ y ∈ Set.Ioo (0:ℝ) 1, ∃ b ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∀ r ∈ Set.Icc b 1, ∀ q, c < radial d a q y r := by
  obtain ⟨y,hy,hu,h⟩ := (select_endpoint hd ha).exists
  obtain ⟨c,hc,hc'⟩ := uniform_lower (x := 1) (radial_cont d ha y) h
  obtain ⟨l,v,⟨hl,hv⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hc'
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hl zero_lt_one)
  obtain ⟨hlb,hpb⟩ := max_lt_iff.mp hb
  exact ⟨y,⟨hy,hu⟩,b,⟨hpb,hb'⟩,c,hc,fun _ hr =>
    hh ⟨hlb.trans_le hr.1,hr.2.trans_lt hv⟩⟩

end
end HeatKernel.FirstFoot.CommonRay
