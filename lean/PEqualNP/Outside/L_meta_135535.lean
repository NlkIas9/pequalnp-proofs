import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135535
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (3092348940548964352 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135535

open PEqualNP.Outside.L_meta_135535 in
theorem PEqualNP.Outside.L_meta_135535 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3092348940548964352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
