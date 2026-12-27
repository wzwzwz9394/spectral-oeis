import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.FiberNumbers

open OAI.NumberTheory.Beal

#check @Spectral.inequality
#check @Cyclic.global_of_spectral
#check @Cyclic.localBridge

example : Spectral.SpectralInequality := Spectral.inequality

theorem sharedCyclicGlobal : Cyclic.Global Cyclic.Shape.Local :=
  Cyclic.global_of_spectral Spectral.inequality Cyclic.localBridge

#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms OAI.NumberTheory.Beal.Cyclic.localBridge
#print axioms OAI.NumberTheory.Beal.Cyclic.global_of_spectral
#print axioms sharedCyclicGlobal
