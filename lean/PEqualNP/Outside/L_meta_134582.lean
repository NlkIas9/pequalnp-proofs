import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134582
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18373277982475209932 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134582

open PEqualNP.Outside.L_meta_134582 in
theorem PEqualNP.Outside.L_meta_134582 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373277982475209932 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
