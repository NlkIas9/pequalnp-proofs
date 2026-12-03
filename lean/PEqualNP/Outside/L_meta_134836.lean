import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134836
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18446727169525805221 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134836

open PEqualNP.Outside.L_meta_134836 in
theorem PEqualNP.Outside.L_meta_134836 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727169525805221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
