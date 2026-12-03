import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135077
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [10, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18014586156669928363 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135077

open PEqualNP.Outside.L_meta_135077 in
theorem PEqualNP.Outside.L_meta_135077 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014586156669928363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
