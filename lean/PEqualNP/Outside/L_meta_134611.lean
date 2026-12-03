import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134611
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (51508815836151550 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134611

open PEqualNP.Outside.L_meta_134611 in
theorem PEqualNP.Outside.L_meta_134611 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (51508815836151550 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
