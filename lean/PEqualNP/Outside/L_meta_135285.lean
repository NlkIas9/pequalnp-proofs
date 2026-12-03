import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135285
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (12659513689032357879 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135285

open PEqualNP.Outside.L_meta_135285 in
theorem PEqualNP.Outside.L_meta_135285 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659513689032357879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
