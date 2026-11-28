import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57917

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [15, 17]⟩], output := 18 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57917

theorem PEqualNP.Outside.L_meta_57917 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165430 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57917.c1, PEqualNP.Outside.L_meta_57917.f1, by decide, by decide⟩
