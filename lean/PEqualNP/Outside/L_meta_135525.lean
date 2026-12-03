import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135525
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [5, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17072281893906481075 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135525

open PEqualNP.Outside.L_meta_135525 in
theorem PEqualNP.Outside.L_meta_135525 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072281893906481075 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
