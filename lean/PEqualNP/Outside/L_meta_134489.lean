import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134489
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [10]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18433139275189911586 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134489

open PEqualNP.Outside.L_meta_134489 in
theorem PEqualNP.Outside.L_meta_134489 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433139275189911586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
