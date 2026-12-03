import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135603
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (14829734573651131136 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135603

open PEqualNP.Outside.L_meta_135603 in
theorem PEqualNP.Outside.L_meta_135603 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829734573651131136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
