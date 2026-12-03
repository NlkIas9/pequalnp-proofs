import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134586
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [10]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (868138153117543048 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134586

open PEqualNP.Outside.L_meta_134586 in
theorem PEqualNP.Outside.L_meta_134586 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868138153117543048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
