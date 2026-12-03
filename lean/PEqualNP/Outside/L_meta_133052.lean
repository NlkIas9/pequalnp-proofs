import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133052
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18446468336724921582 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_133052

open PEqualNP.Outside.L_meta_133052 in
theorem PEqualNP.Outside.L_meta_133052 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446468336724921582 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
