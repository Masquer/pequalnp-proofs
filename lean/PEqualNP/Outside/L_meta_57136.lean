import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57136

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [15, 16]⟩], output := 17 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57136

theorem PEqualNP.Outside.L_meta_57136 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182589 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57136.c1, PEqualNP.Outside.L_meta_57136.f1, by decide, by decide⟩
