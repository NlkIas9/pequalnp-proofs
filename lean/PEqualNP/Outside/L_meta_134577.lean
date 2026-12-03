import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134577
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17203999893694292865 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134577

open PEqualNP.Outside.L_meta_134577 in
theorem PEqualNP.Outside.L_meta_134577 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17203999893694292865 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
