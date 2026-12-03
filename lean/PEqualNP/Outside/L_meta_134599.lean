import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134599
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (14704196340063076522 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134599

open PEqualNP.Outside.L_meta_134599 in
theorem PEqualNP.Outside.L_meta_134599 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14704196340063076522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
