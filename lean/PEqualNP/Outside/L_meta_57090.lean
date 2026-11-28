import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57090

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 6]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [12, 15]⟩], output := 16 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57090

theorem PEqualNP.Outside.L_meta_57090 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181038 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57090.c1, PEqualNP.Outside.L_meta_57090.f1, by decide, by decide⟩
