import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134559
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17010996378171563871 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134559

open PEqualNP.Outside.L_meta_134559 in
theorem PEqualNP.Outside.L_meta_134559 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17010996378171563871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
