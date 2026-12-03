import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134578
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17846361985588068355 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134578

open PEqualNP.Outside.L_meta_134578 in
theorem PEqualNP.Outside.L_meta_134578 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17846361985588068355 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
