import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134111
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (11574252140304008174 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134111

open PEqualNP.Outside.L_meta_134111 in
theorem PEqualNP.Outside.L_meta_134111 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574252140304008174 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
