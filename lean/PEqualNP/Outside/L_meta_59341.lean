import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59341

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [17, 19]⟩], output := 20 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_59341

theorem PEqualNP.Outside.L_meta_59341 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682302 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_59341.c1, PEqualNP.Outside.L_meta_59341.f1, by decide, by decide⟩
