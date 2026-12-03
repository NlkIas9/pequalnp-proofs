import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132451
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17339034491040281395 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_132451

open PEqualNP.Outside.L_meta_132451 in
theorem PEqualNP.Outside.L_meta_132451 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339034491040281395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
