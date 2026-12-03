import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134648
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [10, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (1157652626083286766 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134648

open PEqualNP.Outside.L_meta_134648 in
theorem PEqualNP.Outside.L_meta_134648 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157652626083286766 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
