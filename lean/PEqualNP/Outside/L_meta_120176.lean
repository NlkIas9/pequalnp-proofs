import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120176_aux
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩,
      ⟨GateOp.or, [5, 4]⟩,
      ⟨GateOp.and, [6, 10]⟩,
      ⟨GateOp.or, [12, 11]⟩,
      ⟨GateOp.or, [7, 8]⟩,
      ⟨GateOp.and, [14, 10]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.or, [14, 13]⟩,
      ⟨GateOp.and, [16, 17]⟩], 18⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.L_meta_120176_aux

open PEqualNP.Outside.L_meta_120176_aux in
theorem PEqualNP.Outside.L_meta_120176 : (
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20352099 (5 * i.val + j.val)) C
    ) := ⟨wit, legal, earlier, by decide, by decide +kernel⟩
