import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134560
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (16126489595385741392 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134560

open PEqualNP.Outside.L_meta_134560 in
theorem PEqualNP.Outside.L_meta_134560 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16126489595385741392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
