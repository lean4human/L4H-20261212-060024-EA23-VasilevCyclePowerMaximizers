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
  simpa only [wishpoolCyclePowerEdgeCount, hgraph,
    wishpoolCyclePowerSmallerSide, CyclePowerClassification.smallerSide,
    wishpoolCyclePowerSignedOffsets, CyclePowerClassification.HasSignedOffsets,
    wishpoolCyclePowerIsInterval, CyclePowerClassification.IsCyclicInterval] using
    (CyclePowerClassification.graphPower_isEdgeMaximizer_classification (s := s) hn hs U).2
