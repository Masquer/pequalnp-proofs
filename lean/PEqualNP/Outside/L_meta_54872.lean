import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54872

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [14, 15]⟩], output := 16 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54872

theorem PEqualNP.Outside.L_meta_54872 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17085 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_54872.c1, PEqualNP.Outside.L_meta_54872.f1, by decide, by decide⟩
