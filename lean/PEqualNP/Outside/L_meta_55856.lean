import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55856

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.not, [14]⟩], output := 15 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55856

theorem PEqualNP.Outside.L_meta_55856 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270582689 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_55856.c1, PEqualNP.Outside.L_meta_55856.f1, by decide, by decide⟩
