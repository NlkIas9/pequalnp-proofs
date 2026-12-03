import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134095
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (6221437374409233408 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134095

open PEqualNP.Outside.L_meta_134095 in
theorem PEqualNP.Outside.L_meta_134095 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6221437374409233408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
