import ShrincsGolfCandidate.BigRung.Sec.LayerEarly
import ShrincsGolfCandidate.BigRung.Sec.LayerSplitInit
import ShrincsGolfCandidate.BigRung.Sec.LayerSplitMiddle
import ShrincsGolfCandidate.BigRung.Sec.LayerSplitRun
import ShrincsGolfCandidate.BigRung.Sec.LayerTapeOf

namespace ShrincsGolfCandidate.BigRung.Sec.LayerTape

theorem monitoredLeTapeLayer : LayerStatements.MonitoredLeTapeLayer :=
  monitoredLeTapeLayer_of LayerEarly.earlySearchInvisible LayerEarly.splitSearchPublic
    LayerSplit.merge3Init LayerSplit.layerPlainMiddle LayerSplit.layerSplitRun

end ShrincsGolfCandidate.BigRung.Sec.LayerTape

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerTape.monitoredLeTapeLayer
