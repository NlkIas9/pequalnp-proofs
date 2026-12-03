import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135553
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (2507640777107890176 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135553

open PEqualNP.Outside.L_meta_135553 in
theorem PEqualNP.Outside.L_meta_135553 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2507640777107890176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
