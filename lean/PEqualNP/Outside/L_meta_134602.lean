import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134602
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (4030986623964463354 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134602

open PEqualNP.Outside.L_meta_134602 in
theorem PEqualNP.Outside.L_meta_134602 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4030986623964463354 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
