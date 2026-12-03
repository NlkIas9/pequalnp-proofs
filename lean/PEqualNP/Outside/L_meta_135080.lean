import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135080
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18084956007958612225 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135080

open PEqualNP.Outside.L_meta_135080 in
theorem PEqualNP.Outside.L_meta_135080 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084956007958612225 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
