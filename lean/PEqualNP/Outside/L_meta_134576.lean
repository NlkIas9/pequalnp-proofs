import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134576
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18082140537204292531 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134576

open PEqualNP.Outside.L_meta_134576 in
theorem PEqualNP.Outside.L_meta_134576 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082140537204292531 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
) := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    exact checkRows _ _ _ _ _ _
