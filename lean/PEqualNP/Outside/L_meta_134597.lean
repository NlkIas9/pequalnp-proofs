import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134597
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [8, 14]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17437920092280000785 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134597

open PEqualNP.Outside.L_meta_134597 in
theorem PEqualNP.Outside.L_meta_134597 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17437920092280000785 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
