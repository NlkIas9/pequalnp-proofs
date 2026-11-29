import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66504 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19030517271 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [0, 15]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [2, 17]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [4, 18]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
