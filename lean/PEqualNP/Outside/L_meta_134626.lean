import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134626
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18266456571712101768 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134626

open PEqualNP.Outside.L_meta_134626 in
theorem PEqualNP.Outside.L_meta_134626 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18266456571712101768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
