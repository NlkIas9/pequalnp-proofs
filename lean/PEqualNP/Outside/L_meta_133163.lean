import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133163
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [10, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (16919123079531069439 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_133163

open PEqualNP.Outside.L_meta_133163 in
theorem PEqualNP.Outside.L_meta_133163 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16919123079531069439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
