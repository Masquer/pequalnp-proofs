import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55600

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.and, [0, 2]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [10, 15]⟩], output := 16 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55600

theorem PEqualNP.Outside.L_meta_55600 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4377523 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_55600.c1, PEqualNP.Outside.L_meta_55600.f1, by decide, by decide⟩
