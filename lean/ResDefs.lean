import WeakEntropy

/-!
# Scaling conventions for weakly occupied modes

Here x is the common small parameter and y is a squared symplectic eigenvalue.
The term proportional to (y-1)/4 permits cancellation across different spectra.
-/

noncomputable section
namespace Quantum

def residual (α x y : ℝ) : ℝ :=
  (mode α ((Real.sqrt y - 1) / 2) -
    (if α = 1 then 1 - Real.log x else α / (α - 1)) * ((y - 1) / 4)) / x^α

def limitMode (α c : ℝ) : ℝ :=
  if α = 1 then -(c * Real.log c) else -1 / (α - 1) * c^α

end Quantum
end
