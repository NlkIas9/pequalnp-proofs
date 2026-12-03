import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134106
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17216360656364690833 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134106

open PEqualNP.Outside.L_meta_134106 in
theorem PEqualNP.Outside.L_meta_134106 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216360656364690833 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
