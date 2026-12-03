import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135587
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17462702054741311488 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135587

open PEqualNP.Outside.L_meta_135587 in
theorem PEqualNP.Outside.L_meta_135587 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17462702054741311488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
