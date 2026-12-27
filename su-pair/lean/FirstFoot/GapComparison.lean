/-
A comparison principle for spacings of two infinite ordered arrays.
Only their difference must have an affine period.
-/
import FirstFoot.GapPeak
import FirstFoot.FamilyBarrier

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace GapOrder

structure Solution where
  X : ℝ → ℤ → ℝ
  v : ℝ → ℤ → ℝ
  F : ℝ → ℤ → ℝ
  cont : ∀ i, ContinuousOn (fun t => X t i) (Set.Ici 0)
  strict : ∀ t, 0 < t → StrictMono (X t)
  law : ∀ t, 0 < t → ForceLaw (X t) (F t)
  velocity : ∀ i t, 0 < t → HasDerivAt (fun s => X s i) (v t i) t
  accel : ∀ i t, 0 < t → HasDerivAt (fun s => v s i) (F t i) t

namespace Solution

variable (A B : Solution)

theorem compare {n : ℕ} (hn : 0 < n)
    (ha : ∀ t, 0 < t → ∃ P ≥ 0, Affine n P (step (A.X t) (B.X t)))
    (h₀ : Monotone (step (A.X 0) (B.X 0)))
    (hlim : ∀ i j : ℤ, i ≤ j → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in atTop, (step (A.X t) (B.X t) i-step (A.X t) (B.X t) j)/t < ε)
    {T : ℝ} (ht : 0 < T) :
    Monotone (step (A.X T) (B.X T)) := by
  have hw := family_barrier (indices n)
    (fun p t => value (step (A.X t) (B.X t)) p)
    (fun p t => value (step (A.v t) (B.v t)) p)
    (fun p t => value (step (A.F t) (B.F t)) p)
    (fun p _ => ((B.cont p.1).sub (A.cont p.1)).sub
      ((B.cont (p.1+p.2)).sub (A.cont (p.1+p.2))))
    (fun _ h => sub_nonpos.mpr (h₀ (le_add_of_nonneg_right
      (mem_Ico.mp (mem_product.mp h).2).1)))
    (fun _ h => hlim _ _ (le_add_of_nonneg_right (mem_Ico.mp (mem_product.mp h).2).1))
    (fun p _ t h => ((B.velocity p.1 t h).fun_sub (A.velocity p.1 t h)).fun_sub
      ((B.velocity (p.1+p.2) t h).fun_sub (A.velocity (p.1+p.2) t h)))
    (fun p _ t h => ((B.accel p.1 t h).fun_sub (A.accel p.1 t h)).fun_sub
      ((B.accel (p.1+p.2) t h).fun_sub (A.accel (p.1+p.2) t h)))
    (fun p h t th hv hm => by
      obtain ⟨P,hp,he⟩ := ha t th
      exact finite_peak (A.strict t th) (B.strict t th) (A.law t th) (B.law t th)
        hn hp he h hv hm)
  obtain ⟨P,hp,he⟩ := ha T ht
  intro i j hij
  exact sub_nonpos.mp ((he.reduce hn hp hij).trans (hw _ (member hn i j) T ht))

theorem compare_slopes {n : ℕ} (hn : 0 < n)
    (ha : ∀ t, 0 < t → ∃ P ≥ 0, Affine n P (step (A.X t) (B.X t)))
    (h₀ : Monotone (step (A.X 0) (B.X 0))) {s : ℤ → ℝ} (hs : Monotone s)
    (hd : ∀ i, Tendsto (fun t => step (A.X t) (B.X t) i/t) atTop (𝓝 (s i)))
    {T : ℝ} (ht : 0 < T) :
    Monotone (step (A.X T) (B.X T)) := by
  apply A.compare B hn ha h₀ _ ht
  intro i j hij ε hε
  have h := ((hd i).sub (hd j)).eventually
    (eventually_lt_nhds ((sub_nonpos.mpr (hs hij)).trans_lt hε))
  simp_rw [sub_div]
  exact h

end Solution

end GapOrder

end
end HeatKernel.FirstFoot
