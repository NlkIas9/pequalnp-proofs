import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134631
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [7, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18269128969480237311 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134631

open PEqualNP.Outside.L_meta_134631 in
theorem PEqualNP.Outside.L_meta_134631 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18269128969480237311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
