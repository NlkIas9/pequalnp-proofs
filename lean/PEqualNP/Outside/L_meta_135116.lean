import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135116
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (12586622666772621904 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135116

open PEqualNP.Outside.L_meta_135116 in
theorem PEqualNP.Outside.L_meta_135116 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586622666772621904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
