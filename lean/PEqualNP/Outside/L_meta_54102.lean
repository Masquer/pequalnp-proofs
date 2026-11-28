import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54102

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.or, [11, 14]⟩], output := 15 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54102

theorem PEqualNP.Outside.L_meta_54102 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345407 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_54102.c1, PEqualNP.Outside.L_meta_54102.f1, by decide, by decide⟩
