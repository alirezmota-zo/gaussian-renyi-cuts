import LeanChecker
open Lean

#eval do
  for m in ["Loops", "Walks", "Sampling", "Facets", "WeakValues", "WeakPath", "Oscillators", "StableExamples", "Concavity", "Secant", "WeakEntropy", "ResDefs", "Transfer", "PowerSign", "Scaling", "Below", "Minor", "SpectrumProduct", "Entropy", "QuantumLoops", "Attenuation", "ThirdMoment", "Signed", "RenyiCuts"] do
    IO.println s!"Replaying {m}"
    replayFromImports m.toName
  IO.println "All 24 modules passed LeanChecker.replayFromImports."
