import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55949

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [13, 15]⟩], output := 16 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55949

theorem PEqualNP.Outside.L_meta_55949 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650157 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_55949.c1, PEqualNP.Outside.L_meta_55949.f1, by decide, by decide⟩
