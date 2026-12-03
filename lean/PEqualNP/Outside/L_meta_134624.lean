import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134624
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [6]⟩, ⟨.not, [12]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (9259542123381131127 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134624

open PEqualNP.Outside.L_meta_134624 in
theorem PEqualNP.Outside.L_meta_134624 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542123381131127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
