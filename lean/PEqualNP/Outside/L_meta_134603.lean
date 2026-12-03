import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134603
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18445897517060631055 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134603

open PEqualNP.Outside.L_meta_134603 in
theorem PEqualNP.Outside.L_meta_134603 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445897517060631055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
