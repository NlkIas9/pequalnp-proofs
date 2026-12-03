import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135517
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18392419677987426392 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135517

open PEqualNP.Outside.L_meta_135517 in
theorem PEqualNP.Outside.L_meta_135517 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392419677987426392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
