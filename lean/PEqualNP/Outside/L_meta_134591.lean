import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134591
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (12656527847751759671 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134591

open PEqualNP.Outside.L_meta_134591 in
theorem PEqualNP.Outside.L_meta_134591 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12656527847751759671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
