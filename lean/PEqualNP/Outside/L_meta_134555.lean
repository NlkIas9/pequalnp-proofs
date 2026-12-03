import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134555
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18408744584490778794 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134555

open PEqualNP.Outside.L_meta_134555 in
theorem PEqualNP.Outside.L_meta_134555 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408744584490778794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
