import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134212
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [3, 11]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18379750903006490844 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134212

open PEqualNP.Outside.L_meta_134212 in
theorem PEqualNP.Outside.L_meta_134212 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379750903006490844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
