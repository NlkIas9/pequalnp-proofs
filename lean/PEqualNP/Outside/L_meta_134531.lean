import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134531
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18446180874530111937 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134531

open PEqualNP.Outside.L_meta_134531 in
theorem PEqualNP.Outside.L_meta_134531 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446180874530111937 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
