import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54044

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [12, 14]⟩], output := 15 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54044

theorem PEqualNP.Outside.L_meta_54044 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2330557 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_54044.c1, PEqualNP.Outside.L_meta_54044.f1, by decide, by decide⟩
