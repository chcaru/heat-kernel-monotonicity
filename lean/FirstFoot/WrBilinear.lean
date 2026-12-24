/-
The backward heat equation in each column implies the adjacent bilinear equation.
-/
import FirstFoot.WrRules

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

open Jets

variable {n : ℕ}

def tailBank (p : Bank (n+1)) : Bank n := strip ∘ p

theorem relation (p : Bank (n+2)) :
    minor p (pair n (n+2) (n+1)) * minor (tailBank p) (consecutive (n+1)) -
      minor p (top (n+1) (n+2)) * minor (tailBank p) (top n (n+1)) +
      minor p (consecutive (n+2)) * minor (tailBank p) (top n (n+2)) = 0 := by
  rw [cons_top (n+1),cons_top n,top_pair,top_pair]
  simp only [minor,pair_eq,top_eq]
  exact adjacent (stack n p) (p n) (p (n+1)) (p (n+2))

theorem heat_value (p : Bank (n+2)) :
    heat 1 (spaceJet (minor p) (consecutive (n+2)))
      (spaceJet (minor (tailBank p)) (consecutive (n+1)))
      (timeJet (minor p) (consecutive (n+2)))
      (timeJet (minor (tailBank p)) (consecutive (n+1))) = 0 := by
  dsimp only [heat,spaceJet,timeJet]
  rw [twice,second_order,first_order,first_order]
  linear_combination 2 * relation p + minor p (consecutive (n+2)) * cancellation (tailBank p)

namespace Heat

def wr (f : Heat n) := f.sheet (consecutive n)
def trim (f : Heat (n+1)) := f.select Fin.succ

theorem bilinear (f : Heat (n+2)) : Bilinear 1 f.wr f.trim.wr := fun t _ x => heat_value (f.p t x)

theorem reverse (f : Heat (n+2)) : Bilinear (-1) f.trim.wr f.wr := by
  intro t ht x
  have he := f.bilinear t ht x
  unfold heat at *
  linear_combination -he

end Heat

end Wronskians

end
end HeatKernel.FirstFoot
