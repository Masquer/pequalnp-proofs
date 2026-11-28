import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57564

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [13, 14]⟩], output := 15 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57564

theorem PEqualNP.Outside.L_meta_57564 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6507703 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57564.c1, PEqualNP.Outside.L_meta_57564.f1, by decide, by decide⟩
