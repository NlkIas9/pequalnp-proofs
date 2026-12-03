import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134824
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18445124677512789964 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134824

open PEqualNP.Outside.L_meta_134824 in
theorem PEqualNP.Outside.L_meta_134824 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445124677512789964 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
