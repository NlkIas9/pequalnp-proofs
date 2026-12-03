import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134601
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [10, 13]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (4261117735198558208 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134601

open PEqualNP.Outside.L_meta_134601 in
theorem PEqualNP.Outside.L_meta_134601 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4261117735198558208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
