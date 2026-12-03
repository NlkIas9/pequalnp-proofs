import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135176
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17287330706850613503 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135176

open PEqualNP.Outside.L_meta_135176 in
theorem PEqualNP.Outside.L_meta_135176 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17287330706850613503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
