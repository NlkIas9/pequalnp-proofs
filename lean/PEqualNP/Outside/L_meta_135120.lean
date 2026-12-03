import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135120
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18370742476970782735 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135120

open PEqualNP.Outside.L_meta_135120 in
theorem PEqualNP.Outside.L_meta_135120 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370742476970782735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
