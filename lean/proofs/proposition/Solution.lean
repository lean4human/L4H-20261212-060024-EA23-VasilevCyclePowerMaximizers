-- trureturing-ref: bb03d208a83893ece118e77901e43310203e144a
import Target
import D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerClassification

theorem wishpool_solution : wishpool_target_prop := by
  intro n s k hs hsn hk hkn U hU
  subst k
  have hn : 2 ≤ n := by omega
  have hgraph : wishpoolCyclePower n s =
      D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation.graphPower
        (SimpleGraph.cycleGraph n) s := by
    ext x y
    rfl
  have hClassification :=
    (CyclePowerClassification.graphPower_isEdgeMaximizer_classification (s := s) hn hs U).2
  simp only [wishpoolCyclePowerEdgeCount, hgraph]
  refine hClassification.trans ?_
  by_cases hComplete : n ≤ 2 * s + 1
  · simpa only [if_pos hComplete] using (Iff.rfl : True ↔ True)
  · by_cases hSmall : (CyclePowerClassification.smallerSide U).card ≤ s + 1
    · have hTargetSmall : (wishpoolCyclePowerSmallerSide U).card ≤ s + 1 := hSmall
      have hOffsets :
          (CyclePowerClassification.smallerSide U = ∅ ∨
            CyclePowerClassification.HasSignedOffsets s (CyclePowerClassification.smallerSide U)) ↔
          (wishpoolCyclePowerSmallerSide U = ∅ ∨
            wishpoolCyclePowerSignedOffsets s (wishpoolCyclePowerSmallerSide U)) := Iff.rfl
      simpa only [if_neg hComplete, if_pos hSmall, if_pos hTargetSmall] using hOffsets
    · have hTargetLarge : ¬ (wishpoolCyclePowerSmallerSide U).card ≤ s + 1 := hSmall
      have hInterval : CyclePowerClassification.IsCyclicInterval U ↔
          wishpoolCyclePowerIsInterval U := by
        constructor
        · rintro (rfl | ⟨a, ha⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨a, ha⟩
        · rintro (rfl | ⟨a, ha⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨a, ha⟩
      simpa only [if_neg hComplete, if_neg hSmall, if_neg hTargetLarge] using hInterval
