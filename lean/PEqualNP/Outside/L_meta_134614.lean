import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134614
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [4, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (13513256891807494339 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134614

open PEqualNP.Outside.L_meta_134614 in
theorem PEqualNP.Outside.L_meta_134614 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13513256891807494339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
