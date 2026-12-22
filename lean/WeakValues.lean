import Mathlib.Basic.Real.Basic

/-!
# The seven nontrivial mode expressions of the four-site path

The expressions are total on the real line. Their interpretation as
squared symplectic eigenvalues in WeakPath.lean uses 0 < t < 1/2.
-/

namespace WeakPath
noncomputable section

def D (t : ℝ) : ℝ := (1 - 4*t^2) * (1 - t^2)
def u (t : ℝ) : ℝ := (1 - 3*t^2) / D t
def v (t : ℝ) : ℝ := (1 - 2*t^2) / D t
def w (t : ℝ) : ℝ := (1 - 2*t^2)^2 / D t
def p (t : ℝ) : ℝ := 1 / (1 - 4*t^2)
def q (t : ℝ) : ℝ := 1 / (1 - t^2)
def r (t : ℝ) : ℝ := (1 - 3*t^2 + 2*t^3) / D t
def s (t : ℝ) : ℝ := (1 - 3*t^2 - 2*t^3) / D t

end
end WeakPath
