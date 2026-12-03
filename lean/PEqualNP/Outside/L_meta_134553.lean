import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134553
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [10, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (1881079677439769338 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134553

open PEqualNP.Outside.L_meta_134553 in
theorem PEqualNP.Outside.L_meta_134553 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1881079677439769338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
