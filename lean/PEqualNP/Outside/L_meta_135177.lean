import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135177
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [11]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17365756534662330231 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135177

open PEqualNP.Outside.L_meta_135177 in
theorem PEqualNP.Outside.L_meta_135177 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365756534662330231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
