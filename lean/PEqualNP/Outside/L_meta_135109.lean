import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135109
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (14469441698608840591 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135109

open PEqualNP.Outside.L_meta_135109 in
theorem PEqualNP.Outside.L_meta_135109 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14469441698608840591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
