import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135344
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (15857417572368580590 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135344

open PEqualNP.Outside.L_meta_135344 in
theorem PEqualNP.Outside.L_meta_135344 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15857417572368580590 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
