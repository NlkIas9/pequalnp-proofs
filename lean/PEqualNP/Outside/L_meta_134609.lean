import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134609
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [10, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17650949189765922816 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134609

open PEqualNP.Outside.L_meta_134609 in
theorem PEqualNP.Outside.L_meta_134609 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17650949189765922816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
