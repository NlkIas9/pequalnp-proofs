import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134229
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [11]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18432332624733077525 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134229

open PEqualNP.Outside.L_meta_134229 in
theorem PEqualNP.Outside.L_meta_134229 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432332624733077525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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
