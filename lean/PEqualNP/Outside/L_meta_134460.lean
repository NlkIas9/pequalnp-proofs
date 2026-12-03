import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134460
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (14738539468634263301 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134460

open PEqualNP.Outside.L_meta_134460 in
theorem PEqualNP.Outside.L_meta_134460 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738539468634263301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
