/-
Sum disjoint charge-one shells in increasing order of cost.
-/
import ClassicalGroups.ShellSum

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open EdgeJets
open Lattice (Fiber)

def stack (x : ℝ) : Rows → ℝ
  | [] => 0
  | c::cs => atReal x c + exp (-2*x)*stack x cs

def shells (m r : ℕ) (k : ℕ) := (range k).biUnion (fun i => shell m (r+2*i))

theorem shells_zero (m r : ℕ) : shells m r 0 = ∅ := by simp [shells]

theorem shells_succ (m r k : ℕ) :
    shells m r (k+1) = shell m r ∪ shells m (r+2) k := by
  ext v
  simp only [shells,mem_biUnion,mem_range,mem_union]
  constructor
  · rintro ⟨_|i,hi,hv⟩
    · left;simpa using hv
    right
    exact ⟨i,by omega,by rwa [show r+2+2*i = r+2*i.succ by omega]⟩
  rintro (h|⟨i,hi,hv⟩)
  · exact ⟨0,by omega,by simpa using h⟩
  exact ⟨i+1,by omega,by rwa [show r+2*(i+1) = r+2+2*i by omega]⟩

theorem shells_disjoint (m r k : ℕ) :
    Disjoint (shell m r) (shells m (r+2) k) := by
  have hs (v : Fiber (m+1) 1) (l : ℕ) (h : v ∈ shell m l) : energy v.val = l := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp w.property).2.1
  rw [disjoint_left]
  intro v h hv
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  have := hs v r h
  have := hs v _ hi
  omega

def part (m h : ℕ) (T : ℝ) (v : Fiber (m+1) 1) :=
  exp (-T*(cost v.val-1)) * (jet v.val (m+h) T).det

theorem part_sum (m h : ℕ) (T : ℝ) (hr : r ≤ 31) :
    ∑ v ∈ shell m r, part m h T v =
      exp (-T*(r-1))*∑ v ∈ shell m r, (jet v.val (m+h) T).det := by
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [part,← real_energy,(in_shell hr _).mp hv, Int.cast_natCast]
end
end HeatKernel.FirstFoot.CentralCheck
