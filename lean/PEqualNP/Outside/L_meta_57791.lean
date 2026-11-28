import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57791

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [14, 17]⟩], output := 18 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57791

theorem PEqualNP.Outside.L_meta_57791 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (18108 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57791.c1, PEqualNP.Outside.L_meta_57791.f1, by decide, by decide⟩
