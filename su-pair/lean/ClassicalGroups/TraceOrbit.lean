/-
The two distinct permutation classes at the first nonzero energy.
-/
import ClassicalGroups.FirstModes

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

def center (hn : 0 < n) (k : ℕ) : Label n := (representative hn (band n k)).choose

theorem form (hn : 0 < n) (k : ℕ) :
    ∃ c : ℤ, (center hn k).val = fun i => band n k i + c :=
  (representative hn (band n k)).choose_spec

def list (hn : 0 < n) (k : ℕ) (σ : Equiv.Perm (Fin n)) : Label n :=
  ⟨(center hn k).val ∘ σ,by
    rw [show ∑ i, ((center hn k).val ∘ σ) i = ∑ i, (center hn k).val i from Equiv.sum_comp _ _]
    exact (center hn k).property⟩

theorem list_form (hn : 0 < n) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∃ c : ℤ, (list hn k σ).val = fun i => band n k (σ i) + c := by
  obtain ⟨c,h⟩ := form hn k
  exact ⟨c,by simp [list,h,Function.comp_def]⟩

theorem list_inj (hn : 0 < n) (k : ℕ) : Function.Injective (list hn k) := by
  intro σ τ he
  have h := congrArg Subtype.val he
  obtain ⟨c,hc⟩ := form hn k
  change (center hn k).val ∘ σ = (center hn k).val ∘ τ at h
  rw [hc] at h
  apply Equiv.ext
  intro i
  exact (band_inc n k).injective (add_right_cancel (congrFun h i))

def packet (hn : 0 < n) (k : ℕ) : Finset (Label n) := univ.map ⟨list hn k,list_inj hn k⟩

theorem packet_card (hn : 0 < n) (k : ℕ) : #(packet hn k) = n.factorial := by
  simp [packet,Fintype.card_perm]

theorem packet_sum (hn : 0 < n) (hk : k ≤ n) {l : Label n} (h : l ∈ packet hn k) :
    ∃ c : ℤ, (∑ i, l.val i) = (Weyl.degree n:ℤ)-k+n*c := by
  obtain ⟨σ,_,rfl⟩ := mem_map.mp h
  obtain ⟨c,hc⟩ := list_form hn k σ
  refine ⟨c,?_⟩
  change ∑ i, (list hn k σ).val i = _
  rw [hc,sum_add_distrib,Equiv.sum_comp σ (band n k),band_total hk,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem separate (hn : 3 ≤ n) :
    Disjoint (packet (by omega : 0 < n) 1) (packet (by omega : 0 < n) (n-1)) := by
  refine disjoint_left.mpr ?_
  intro l hl hr
  obtain ⟨a,ha⟩ := packet_sum _ (by omega) hl
  obtain ⟨b,hb⟩ := packet_sum _ (by omega) hr
  have he : (n:ℤ)*(b-a) = (n:ℤ)-2 := by rw [mul_sub];omega
  rcases le_or_gt b a with h|h
  · have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (sub_nonpos.mpr h)
    omega
  have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ b-a by omega) (Int.natCast_nonneg n)
  omega


theorem in_packet (hn : 0 < n) (l : Label n) (σ : Equiv.Perm (Fin n)) (c : ℤ)
    (h : l.val ∘ σ = fun i => band n k i+c) : l ∈ packet hn k := by
  obtain ⟨a,ha⟩ := list_form hn k σ.symm
  refine mem_map.mpr ⟨σ.symm,mem_univ _,LateTime.same_label ⟨a-c,?_⟩⟩
  intro i
  change (list hn k σ.symm).val i = _
  have he := congrFun h (σ.symm i)
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at he
  rw [ha,he]
  ring

theorem inside (hn : 3 ≤ n) (hu : ∑ i, u i = 0) (ht : 0 < t)
    (hk : k = 1 ∨ k = n-1) {l : Label n} (h : l ∈ packet (by omega : 0 < n) k) :
    summand t u l.val = (n:ℂ)*tone (direction k) u*(exp (-t*first n):ℂ) := by
  have h0 : 0 < n := by omega
  obtain ⟨σ,_,he⟩ := mem_map.mp h
  rw [← he]
  obtain ⟨a,ha⟩ := form h0 k
  change summand _ _ ((center h0 k).val ∘ σ) = _
  rw [permute_summand ht,ha,constant_term h0 hu,primary_term hn hu ht hk]

theorem outside (hn : 3 ≤ n) {l : Label n}
    (hl : l ∉ packet (by omega : 0 < n) 1) (hr : l ∉ packet (by omega : 0 < n) (n-1))
    (he : casimir l.val ≤ first n) :
    ∃ a : ℂ, ∀ x : Vec n, ∑ i, x i = 0 → ∀ t > (0:ℝ), summand t x l.val = a := by
  have h0 : 0 < n := by omega
  by_cases hi : Function.Injective l.val
  · let σ := Tuple.sort l.val
    have hh := classification hn ((Tuple.monotone_sort l.val).strictMono_of_injective
      (hi.comp σ.injective)) (by rw [Torus.casimir_permute];exact he)
    rcases hh with ⟨c,hc⟩ | ⟨k,hk,c,hc⟩
    · refine ⟨1,fun x hx t ht => ?_⟩
      rw [← permute_summand ht x l.val σ,hc,constant_term h0 hx,base_term h0 hx ht]
    rcases hk with rfl | rfl
    · exact (hl (in_packet h0 l σ c hc)).elim
    exact (hr (in_packet h0 l σ c hc)).elim
  exact ⟨0,fun x _ t _ => singular t x hi⟩
end
end HeatKernel.FirstFoot.Spectral
