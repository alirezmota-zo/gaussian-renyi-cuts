import WeakPath
import Transfer

/-! The exact cancellation of traces makes the subleading term decisive. -/
noncomputable section
open Filter Set Topology WeakPath
namespace Quantum

def contribution (α y : ℝ) : ℝ := mode α ((Real.sqrt y - 1) / 2)

theorem vacuum {α : ℝ} (ha : 0 < α) : contribution α 1 = 0 := by
  norm_num [contribution, mode, Real.zero_rpow ha.ne']

private theorem bounds {t : ℝ} (h : t ∈ Ioo 0 (1/2)) :
    0 < t ∧ 0 < 1 - 4*t^2 ∧ 0 < 1 - t^2 := by
  obtain ⟨hl,hu⟩ := h
  have hh := mul_pos (show 0 < 1/2-t by linarith) (show 0 < 1/2+t by linarith)
  exact ⟨hl, by nlinarith, by nlinarith⟩

theorem right_small : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (1/2) := by
  exact Ioo_mem_nhdsGT (by norm_num)

theorem cancel_trace {t : ℝ} (ht : t ∈ Ioo 0 (1/2)) :
    2*((u t - 1)/4) + 2*((v t - 1)/4) - (w t - 1)/4 - (p t - 1)/4 -
    (q t - 1)/4 - (r t - 1)/4 - (s t - 1)/4 = 0 := by
  obtain ⟨h0, h1, h2⟩ := bounds ht
  unfold u v w p q r s D
  have hne : 1 - t^2*4 ≠ 0 := by linarith
  rw [show 4*t^2 = t^2*4 by ring]
  field_simp [hne]
  ring

private theorem scaling (y g : ℝ → ℝ) {c : ℝ} (hg : Continuous g) (h0 : g 0 = c)
    (he : ∀ t : ℝ, 0 < t → 0 < 1 - 4*t^2 → 0 < 1 - t^2 →
      (y t - 1) / t^2 = g t / D t) :
    Tendsto (fun t => (y t - 1) / t^2) (𝓝[>] 0) (𝓝 c) := by
  have hd : Continuous D := by unfold D; fun_prop
  have hd0 : D 0 = 1 := by norm_num [D]
  have lim := (hg.tendsto 0).div (hd.tendsto 0) (by simp [hd0])
  rw [h0, hd0, div_one] at lim
  refine (lim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [right_small] with t ht
  obtain ⟨h,h',h''⟩ := bounds ht
  exact (he t h h' h'').symm

theorem lim_u : Tendsto (fun t => (u t - 1) / t^2) (𝓝[>] 0) (𝓝 2) := by
  refine scaling u (fun t => 2 - 4*t^2) (by fun_prop) (by norm_num) ?_
  intro t h h' h''
  unfold u D
  have hne : 1 - t^2*4 ≠ 0 := by linarith
  rw [show 4*t^2 = t^2*4 by ring]
  field_simp [hne]
  ring

theorem lim_v : Tendsto (fun t => (v t - 1) / t^2) (𝓝[>] 0) (𝓝 3) := by
  refine scaling v (fun t => 3 - 4*t^2) (by fun_prop) (by norm_num) ?_
  intro t h h' h''
  unfold v D
  have hne : 1 - t^2*4 ≠ 0 := by linarith
  rw [show 4*t^2 = t^2*4 by ring]
  field_simp [hne]
  ring

theorem lim_w : Tendsto (fun t => (w t - 1) / t^2) (𝓝[>] 0) (𝓝 1) := by
  refine scaling w (fun t => 1) (by fun_prop) (by norm_num) ?_
  intro t h h' h''
  unfold w D
  have hne : 1 - t^2*4 ≠ 0 := by linarith
  rw [show 4*t^2 = t^2*4 by ring]
  field_simp [hne]
  ring

theorem lim_p : Tendsto (fun t => (p t - 1) / t^2) (𝓝[>] 0) (𝓝 4) := by
  refine scaling p (fun t => 4*(1-t^2)) (by fun_prop) (by norm_num) ?_
  intro t h h' h''
  unfold p D
  have hne : 1 - t^2*4 ≠ 0 := by linarith
  rw [show 4*t^2 = t^2*4 by ring]
  field_simp [hne]
  ring

theorem lim_q : Tendsto (fun t => (q t - 1) / t^2) (𝓝[>] 0) (𝓝 1) := by
  refine scaling q (fun t => 1 - 4*t^2) (by fun_prop) (by norm_num) ?_
  intro t h h' h''
  unfold q D
  have hne : 1 - t^2*4 ≠ 0 := by linarith
  rw [show 4*t^2 = t^2*4 by ring]
  field_simp [hne]
  ring

theorem lim_r : Tendsto (fun t => (r t - 1) / t^2) (𝓝[>] 0) (𝓝 2) := by
  refine scaling r (fun t => 2 - 4*t^2 + 2*t) (by fun_prop) (by norm_num) ?_
  intro t h h' h''
  unfold r D
  have hne : 1 - t^2*4 ≠ 0 := by linarith
  rw [show 4*t^2 = t^2*4 by ring]
  field_simp [hne]
  ring

theorem lim_s : Tendsto (fun t => (s t - 1) / t^2) (𝓝[>] 0) (𝓝 2) := by
  refine scaling s (fun t => 2 - 4*t^2 - 2*t) (by fun_prop) (by norm_num) ?_
  intro t h h' h''
  unfold s D
  have hne : 1 - t^2*4 ≠ 0 := by linarith
  rw [show 4*t^2 = t^2*4 by ring]
  field_simp [hne]
  ring

end Quantum
end
