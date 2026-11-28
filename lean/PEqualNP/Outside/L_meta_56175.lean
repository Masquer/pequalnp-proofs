import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_56175

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.not, [5]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [11, 15]⟩], output := 16 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_56175

theorem PEqualNP.Outside.L_meta_56175 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274909881 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_56175.c1, PEqualNP.Outside.L_meta_56175.f1, by decide, by decide⟩
