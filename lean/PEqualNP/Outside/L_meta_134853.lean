import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134853
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [8, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (3698915930271510768 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134853

open PEqualNP.Outside.L_meta_134853 in
theorem PEqualNP.Outside.L_meta_134853 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3698915930271510768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
