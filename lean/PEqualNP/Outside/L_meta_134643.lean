import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134643
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 11]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [9, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (3472539197177651264 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134643

open PEqualNP.Outside.L_meta_134643 in
theorem PEqualNP.Outside.L_meta_134643 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472539197177651264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
