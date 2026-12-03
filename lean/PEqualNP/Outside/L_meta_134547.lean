import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134547
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (13813101984310432017 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134547

open PEqualNP.Outside.L_meta_134547 in
theorem PEqualNP.Outside.L_meta_134547 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13813101984310432017 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
