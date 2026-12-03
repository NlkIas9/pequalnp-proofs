import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134854
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18155119439324095989 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134854

open PEqualNP.Outside.L_meta_134854 in
theorem PEqualNP.Outside.L_meta_134854 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18155119439324095989 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
