import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134630
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (14770217273939986440 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134630

open PEqualNP.Outside.L_meta_134630 in
theorem PEqualNP.Outside.L_meta_134630 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770217273939986440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
