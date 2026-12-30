module

public import GraphPuzzles.UnitFlows.Gauge
public import GraphPuzzles.UnitFlows.Test
public import GraphPuzzles.UnitFlows.Fixed
public import GraphPuzzles.UnitFlows.Bounds
public import GraphPuzzles.UnitFlows.Extract

@[expose] public section

/-!
# Extending the test map over the cones

Outside the collar we evaluate the test at gauge one. The disc coordinate
controls the norm and the twice-rotating frame. Moving inward across the
collar first takes the norm all the way to N, and then fills the interior
at this norm. The frame already extends continuously over the disc.

If N has no flow, this extension avoids zero. Equivariance is required
only outside the collar.
-/

noncomputable section
namespace GraphPuzzles.UnitFlows

def radial (ε : ℝ) (x : X) : X := (max ε (gauge x))⁻¹ • x

def time (ε : ℝ) (x : X) : ℝ :=
  min 1 (max (2 - gauge x / ε) (max 0 (2 * ‖(radial ε x).2.1‖ - 1)))

def extension (N : Seminorm ℝ E) (L ε : ℝ) (x : X) : Y :=
  test (blend N (time ε x)) L 1 (radial ε x)

theorem extension_continuous (N : Seminorm ℝ E) (hN : Positive N) (L : ℝ)
    {ε : ℝ} (he : 0 < ε) : Continuous (extension N L ε) := by
  have hr : Continuous (radial ε) := by
    unfold radial
    exact ((continuous_const.max continuous_gauge).inv₀
      (fun _ ↦ (lt_max_of_lt_left he).ne')).smul continuous_id
  have ht : Continuous (time ε) := by
    unfold time
    exact continuous_const.min ((continuous_const.sub (continuous_gauge.div_const ε)).max
      (continuous_const.max ((continuous_const.mul hr.snd.fst.norm).sub continuous_const)))
  have hh : Continuous fun x : X ↦ (time ε x, (1 : ℝ), radial ε x) :=
    ht.prodMk (continuous_const.prodMk hr)
  unfold extension
  simpa only [Function.comp_def] using (test_continuous N hN L).comp hh

/-- When the disc coordinate is interior, a zero on the domain boundary
would give a repeated spoke or one of the two forbidden zero heights. -/
private theorem test_interior {M : Seminorm ℝ E} (hM : Positive M) (hs : Strict M)
    {L : ℝ} (hL : 1 < L) (hb : ∀ w, M w = 1 → ‖w‖ < L)
    {x : X} (hx : gauge x ≤ 1) (hz : ‖x.2.1‖ < 1) (ht : test M L 1 x = 0) :
    gauge x < 1 := by
  obtain ⟨_, hgap, hu, hv⟩ := test_zero hM hs ht
  obtain ⟨ha, hb', hu', hv'⟩ := test_bounds hL hb ht
  obtain ⟨hp, hg⟩ := max_le_iff.mp hx
  apply gauge_lt_one
  · simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hp
    have hheight (u : ℝ) (hl : -1 ≤ u) (hn : 1 + u ≠ 0) (hr : u < 1) : |u| < 1 :=
      abs_lt.mpr ⟨lt_of_le_of_ne hl (fun e ↦ hn (by rw [← e, add_neg_cancel])), hr⟩
    simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hz, ha, hb', hheight _ hp.2.2.2.1.1 hu hu', hheight _ hp.2.2.2.2.1 hv hv'⟩
  · intro i
    have hi := (Finset.sup'_le_iff _ _).mp hg i (Finset.mem_univ _)
    rw [div_le_iff₀ (by positivity), one_mul] at hi
    exact lt_of_le_of_ne hi (hgap i)

theorem extension_ne {N : Seminorm ℝ E} (hN : Positive N) (hs : Strict N) (hn : ¬ HasFlow N)
    {L ε : ℝ} (hL : 1 < L) (hb : ∀ t w, blend N t w = 1 → ‖w‖ < L) (he : 0 < ε)
    (x : X) : extension N L ε x ≠ 0 := by
  intro hz
  unfold extension at hz
  by_cases ht : time ε x = 1
  · rw [ht, blend_one] at hz
    exact hn (test_zero hN hs hz).1
  have hlt : max (2 - gauge x / ε) (max 0 (2 * ‖(radial ε x).2.1‖ - 1)) < 1 :=
    lt_of_not_ge fun h ↦ ht (min_eq_left h)
  obtain ⟨hleft, hright⟩ := max_lt_iff.mp hlt
  have hg : ε < gauge x := by
    have hg' : 1 < gauge x / ε := by linarith
    simpa using (lt_div_iff₀ he).mp hg'
  have hr : gauge (radial ε x) = 1 := by
    have hp := he.trans hg
    rw [radial, max_eq_right hg.le, gauge_smul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hd : ‖(radial ε x).2.1‖ < 1 := by linarith [(max_lt_iff.mp hright).2]
  exact hr.not_lt (test_interior (blend_positive N hN _) (blend_strict N hs _) hL (hb _)
    hr.le hd hz)

private theorem time_zero {ε : ℝ} (he : 0 < ε) {x : X} (hx : 2 * ε ≤ gauge x)
    (hd : ‖(radial ε x).2.1‖ ≤ 1 / 2) : time ε x = 0 := by
  have h₁ : 2 - gauge x / ε ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ he).mpr hx)
  have h₂ : 2 * ‖(radial ε x).2.1‖ - 1 ≤ 0 := by linarith
  rw [time, max_eq_left h₂, max_eq_right h₁, min_eq_right zero_le_one]

theorem extension_turn (N : Seminorm ℝ E) (L : ℝ) {ε : ℝ} (he : 0 < ε)
    {x : X} (hx : 2 * ε ≤ gauge x) :
    extension N L ε (turn x) = turnY (extension N L ε x) := by
  have hr : radial ε (turn x) = turn (radial ε x) := by
    rw [radial, gauge_turn, radial, map_smul]
  have ht : time ε (turn x) = time ε x := by
    simp only [time, hr, gauge_turn]
    rw [show (turn (radial ε x)).2.1 = ω * (radial ε x).2.1 from rfl, norm_mul,
      norm_ω, one_mul]
  rw [extension, ht, hr, extension]
  apply test_turn
  exact (le_total _ _).imp (time_zero he hx) id

theorem extension_pole (N : Seminorm ℝ E) {L ε : ℝ} (hL : 1 < L) (he : 0 < ε)
    (he' : 2 * ε ≤ 1) (u v : ℝ) (huv : max |u| |v| = 1) :
    ∃ a b : ℝ, extension N L ε (pole u v) = (0, fun _ => a, fun _ => b) ∧
      signOK u a ∧ signOK v b := by
  have hg : gauge (pole u v) = 1 := (gauge_pole _ _).trans huv
  have hr : radial ε (pole u v) = pole u v := by
    rw [radial, hg, max_eq_right (by linarith : ε ≤ 1), inv_one, one_smul]
  have ht := time_zero he (he'.trans hg.ge) (by rw [hr]; norm_num [pole])
  rw [extension, hr, ht, blend_zero]
  exact test_pole hL u v

end GraphPuzzles.UnitFlows
