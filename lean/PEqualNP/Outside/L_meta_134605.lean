import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134605
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (16927623640150438131 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134605

open PEqualNP.Outside.L_meta_134605 in
theorem PEqualNP.Outside.L_meta_134605 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927623640150438131 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
