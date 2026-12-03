import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135119
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18443893409224524559 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135119

open PEqualNP.Outside.L_meta_135119 in
theorem PEqualNP.Outside.L_meta_135119 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443893409224524559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
