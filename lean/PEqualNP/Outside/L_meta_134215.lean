import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134215
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [11]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17361939663792768295 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134215

open PEqualNP.Outside.L_meta_134215 in
theorem PEqualNP.Outside.L_meta_134215 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361939663792768295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
