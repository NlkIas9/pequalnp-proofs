import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135530
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17866044315235516501 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135530

open PEqualNP.Outside.L_meta_135530 in
theorem PEqualNP.Outside.L_meta_135530 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17866044315235516501 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
