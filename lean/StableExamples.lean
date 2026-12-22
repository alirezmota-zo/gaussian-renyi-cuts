import WeakPath
import Oscillators
import Walks

/-!
# Stability of the two four-site examples

The spectral bounds for both examples imply positive definiteness of
the two shifts required by the loop expansion.
-/

namespace Oscillators

theorem stable : GaussianLoops.Stable P := by
  apply (GaussianLoops.stable_iff P_hermitian).mpr
  exact fun i => P_bounds (P_hermitian.eigenvalues_mem_spectrum_real i)

end Oscillators

namespace WeakPath

theorem stable {t : ℝ} (ht : 0 < t) (hh : t < 1/2) : GaussianLoops.Stable (P t) := by
  apply (GaussianLoops.stable_iff (P_hermitian t)).mpr
  exact fun i => P_bounds ht hh ((P_hermitian t).eigenvalues_mem_spectrum_real i)

end WeakPath

#print axioms Oscillators.stable
#print axioms WeakPath.stable
