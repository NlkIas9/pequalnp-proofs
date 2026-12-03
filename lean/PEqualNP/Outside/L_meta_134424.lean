import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134424
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (14414580538523959536 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134424

open PEqualNP.Outside.L_meta_134424 in
theorem PEqualNP.Outside.L_meta_134424 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14414580538523959536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
