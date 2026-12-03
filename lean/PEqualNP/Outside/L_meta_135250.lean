import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135250
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [4, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [10, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (14757245211101650780 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135250

open PEqualNP.Outside.L_meta_135250 in
theorem PEqualNP.Outside.L_meta_135250 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757245211101650780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
