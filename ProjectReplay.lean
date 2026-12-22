import LeanChecker
open Lean

#eval do
  for m in ["Loops", "Walks", "Sampling", "Atoms", "PairRate", "Cost", "Facets", "WeakValues", "WeakPath", "Oscillators", "StableExamples", "Concavity", "Secant", "WeakEntropy", "ResDefs", "Transfer", "PowerSign", "Scaling", "Below", "Minor", "SpectrumProduct", "Entropy", "QuantumLoops", "Attenuation", "ThirdMoment", "GaussianWire"] do
    IO.println s!"Replaying {m}"
    replayFromImports m.toName
  IO.println "All 26 modules passed LeanChecker.replayFromImports."
