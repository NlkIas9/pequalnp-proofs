import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133029
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (12370130922084861952 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_133029

open PEqualNP.Outside.L_meta_133029 in
theorem PEqualNP.Outside.L_meta_133029 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370130922084861952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
