import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135230
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18014285336807403008 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135230

open PEqualNP.Outside.L_meta_135230 in
theorem PEqualNP.Outside.L_meta_135230 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014285336807403008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
