import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134551
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (8964428291019164808 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134551

open PEqualNP.Outside.L_meta_134551 in
theorem PEqualNP.Outside.L_meta_134551 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8964428291019164808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
