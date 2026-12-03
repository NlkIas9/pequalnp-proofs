import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134463
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (8141629238551511176 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134463

open PEqualNP.Outside.L_meta_134463 in
theorem PEqualNP.Outside.L_meta_134463 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8141629238551511176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
