import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135118
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [6, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (6347925160438856908 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135118

open PEqualNP.Outside.L_meta_135118 in
theorem PEqualNP.Outside.L_meta_135118 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6347925160438856908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
