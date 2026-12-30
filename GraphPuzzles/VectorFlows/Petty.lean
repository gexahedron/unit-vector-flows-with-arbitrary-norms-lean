module

public import GraphPuzzles.VectorFlows.Uniform
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Four equilateral points in a real normed space

For a fixed unit vector u, consider all x with ‖x‖ = ‖x − u‖ = 1.
We show that this locus cuts each open half-plane bounded by ℝu
in a segment, possibly a point. Rotating the half-plane from one side
of a given triangle to the other then extends that triangle to a
four-point equilateral set. This proves the consequence of Petty's
theorem used in Lemma 4.1.
-/

namespace GraphPuzzles.VectorFlows

namespace Petty

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u x y z w : X}

private theorem prolong (hx : ‖x‖ = 1) (hxu : ‖x - u‖ = 1) {a : ℝ} (ha : 0 ≤ a)
    (he : z = x + a • u) : 1 ≤ ‖z‖ := by
  have h := norm_add_le (a • (x - u)) z
  rw [show a • (x - u) + z = (1 + a) • x by rw [he]; module,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 1 + a), abs_of_nonneg ha, hx, hxu] at h
  linarith

private theorem scale_le (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (hxu : ‖x - u‖ = 1)
    (hy : ‖y‖ = 1) (hyu : ‖y - u‖ = 1)
    {a b : ℝ} (hb : 0 < b) (he : x = a • u + b • y) : 1 ≤ b := by
  rcases le_total a 0 with ha | ha
  · have h := prolong hx hxu (neg_nonneg.mpr ha) (z := b • y) (by rw [he]; module)
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hb, hy] using h
  · have h := norm_add_le (a • u) (b • y)
    rw [← he, hx, norm_smul, norm_smul, hu, hy, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_pos hb] at h
    have hh := prolong (u := -u) hxu (by simpa using hx) (a := a + b - 1)
      (by linarith) (z := b • (y - u)) (by rw [he]; module)
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hb, hyu] using hh

private theorem height_le (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (hxu : ‖x - u‖ = 1)
    (hy : ‖y‖ = 1) (hyu : ‖y - u‖ = 1)
    {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hex : x = a • u + b • w) (hey : y = c • u + d • w) : d ≤ b := by
  apply (one_le_div hd).mp
  apply scale_le hu hx hxu hy hyu (div_pos hb hd) (a := a - b / d * c)
  rw [hex, hey, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hd.ne']
  module

private theorem norm_interpolate (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ‖(1 - t) • x + t • y‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hx, hy, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  linarith

private theorem interpolate_aux (hx : ‖x‖ = 1) (hxu : ‖x - u‖ = 1)
    (hy : ‖y‖ = 1) (hyu : ‖y - u‖ = 1) {a : ℝ} (ha : 0 ≤ a) (he : y = x + a • u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : z = (1 - t) • x + t • y) :
    ‖z‖ = 1 ∧ ‖z - u‖ = 1 := by
  have hz' : z - u = (1 - t) • (x - u) + t • (y - u) := by rw [hz]; module
  constructor
  · apply le_antisymm (hz ▸ norm_interpolate hx hy ht)
    apply prolong hx hxu (mul_nonneg ht.1 ha)
    rw [hz, he]; module
  · apply le_antisymm (hz' ▸ norm_interpolate hxu hyu ht)
    apply prolong (u := -u) hyu (by simpa using hy) (mul_nonneg (sub_nonneg.mpr ht.2) ha)
    rw [hz, he]; module

private theorem interpolate (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (hxu : ‖x - u‖ = 1)
    (hy : ‖y‖ = 1) (hyu : ‖y - u‖ = 1)
    {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hex : x = a • u + b • w) (hey : y = c • u + d • w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : z = (1 - t) • x + t • y) :
    ‖z‖ = 1 ∧ ‖z - u‖ = 1 := by
  have hbd := le_antisymm (height_le hu hy hyu hx hxu hd hb hey hex)
    (height_le hu hx hxu hy hyu hb hd hex hey)
  subst d
  rcases le_total a c with h | h
  · exact interpolate_aux hx hxu hy hyu (sub_nonneg.mpr h) (by rw [hex, hey]; module) ht hz
  · exact interpolate_aux hy hyu hx hxu (sub_nonneg.mpr h) (by rw [hex, hey]; module)
      (t := 1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ (by rw [hz]; module)

private theorem between {v : X} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (hxu : ‖x - u‖ = 1)
    (hy : ‖y‖ = 1) (hyu : ‖y - u‖ = 1)
    {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hex : x = a • u + b • w) (hey : y = c • u + d • w)
    (hxv : ‖x - v‖ ≤ 1) (hyv : 1 ≤ ‖y - v‖) :
    ∃ z, ‖z‖ = 1 ∧ ‖z - u‖ = 1 ∧ ‖z - v‖ = 1 := by
  let f (t : ℝ) := (1 - t) • x + t • y
  have hc : Continuous (fun t ↦ ‖f t - v‖) :=
    (((continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)).sub continuous_const).norm
  have hi : (1 : ℝ) ∈ Set.Icc ‖f 0 - v‖ ‖f 1 - v‖ := by simpa [f] using And.intro hxv hyv
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hi
  obtain ⟨h, h'⟩ := interpolate hu hx hxu hy hyu hb hd hex hey ht (z := f t) rfl
  exact ⟨_, h, h', he⟩

/-- Turn the half-plane containing v towards u − v through a third direction. -/
private theorem rotate [FiniteDimensional ℝ X] (hX : 3 ≤ Module.finrank ℝ X)
    {v : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u - v‖ = 1) :
    ∃ w : ℝ → X, Continuous w ∧ w 0 = v ∧ w 1 = u - v ∧ ∀ s, w s ∉ ℝ ∙ u := by
  have hvu : v ∉ ℝ ∙ u := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    rw [← ha, norm_smul, hu, Real.norm_eq_abs, mul_one] at hv
    rcases (abs_eq zero_le_one).mp hv with rfl | rfl
    · simp [← ha] at huv
    · rw [← ha, neg_smul, one_smul, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hu] at huv
      norm_num at huv
  let S := Submodule.span ℝ (Set.range ![u,v])
  have hS : Module.finrank ℝ S ≤ 2 := by
    simpa only [Fintype.card_fin, Set.finrank, S] using (finrank_range_le_card (R := ℝ) ![u,v])
  obtain ⟨r, hr⟩ := S.exists_of_finrank_lt (by omega)
  have huS : u ∈ S := Submodule.subset_span (show u ∈ Set.range ![u,v] from ⟨0, rfl⟩)
  have hvS : v ∈ S := Submodule.subset_span (show v ∈ Set.range ![u,v] from ⟨1, rfl⟩)
  let w (s : ℝ) := s • u + (1 - 2*s) • v + (s*(1-s)) • r
  have h0 : w 0 = v := by simp [w]
  have h1 : w 1 = u - v := by
    simp only [w, one_smul, mul_one, sub_self, mul_zero, zero_smul, add_zero,
      show (1 : ℝ) - 2 = -1 by norm_num, neg_smul]
    rw [sub_eq_add_neg]
  refine ⟨w, ?_, h0, h1, ?_⟩
  · unfold w
    fun_prop
  · intro s hs
    have hsS : w s ∈ S := (Submodule.span_singleton_le_iff_mem u S).mpr huS hs
    have he : s * (1 - s) = 0 := by
      by_contra hn
      apply hr _ hn
      exact (S.add_mem_iff_right (S.add_mem (S.smul_mem s huS)
        (S.smul_mem (1 - 2*s) hvS))).mp hsS
    rcases mul_eq_zero.mp he with h | h
    · rw [h, h0] at hs
      exact hvu hs
    · rw [(sub_eq_zero.mp h).symm, h1] at hs
      apply hvu
      have hh := (ℝ ∙ u).sub_mem (Submodule.mem_span_singleton_self u) hs
      rwa [sub_sub_cancel] at hh

private abbrev J := Set.Icc (-1 : ℝ) 1

private theorem extend {v : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u - v‖ = 1)
    (w : ℝ → X) (hw : Continuous w) (h0 : w 0 = v) (h1 : w 1 = u - v)
    (hne : ∀ s, w s ∉ ℝ ∙ u) :
    ∃ z, ‖z‖ = 1 ∧ ‖z - u‖ = 1 ∧ ‖z - v‖ = 1 := by
  let p (s t : ℝ) := -t • u + (1 - |t|) • w s
  have hp (s t : ℝ) : p s t ≠ 0 := by
    intro h
    have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
    by_cases hz : 1 - |t| = 0
    · simp [p, hz, hu'] at h
      simp [h] at hz
    · apply hne s
      apply ((ℝ ∙ u).smul_mem_iff hz).mp
      rw [eq_neg_of_add_eq_zero_right h]
      exact (ℝ ∙ u).neg_mem ((ℝ ∙ u).smul_mem _ (Submodule.mem_span_singleton_self u))
  let q (s t : ℝ) := ‖p s t‖⁻¹ • p s t
  have hpc : Continuous (fun st : ℝ × ℝ ↦ p st.1 st.2) := by
    unfold p
    fun_prop
  have hqc : Continuous (fun st : ℝ × ℝ ↦ q st.1 st.2) :=
    (hpc.norm.inv₀ (fun st ↦ norm_ne_zero_iff.mpr (hp _ _))).smul hpc
  have hqu (s t : ℝ) : ‖q s t‖ = 1 := by
    unfold q
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hp s t))
  have hl (s : ℝ) : q s (-1) = u := by simp [q, p, hu]
  have hr (s : ℝ) : ‖q s 1 - u‖ = 2 := by
    rw [show q s 1 = -u by simp [q, p, hu], show -u - u = -(u + u) by abel,
      norm_neg, ← two_smul ℝ, norm_smul, hu]
    norm_num
  have any (s : ℝ) : ∃ t : J, ‖q s t - u‖ = 1 := by
    have hc : Continuous (fun t ↦ ‖q s t - u‖) :=
      ((hqc.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm
    have h : (1 : ℝ) ∈ Set.Icc ‖q s (-1) - u‖ ‖q s 1 - u‖ := by
      rw [hl, hr, sub_self, norm_zero]
      exact ⟨zero_le_one, by norm_num⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn h
    exact ⟨⟨t,ht⟩, he⟩
  have coeff (s : ℝ) (t : J) (h : ‖q s t - u‖ = 1) :
      ∃ a b : ℝ, 0 < b ∧ q s t = a • u + b • w s := by
    have ht : |t.val| < 1 := by
      rw [abs_lt]
      refine ⟨lt_of_le_of_ne t.property.1 ?_, lt_of_le_of_ne t.property.2 ?_⟩
      · intro he
        rw [← he, hl, sub_self, norm_zero] at h
        exact zero_ne_one h
      · intro he
        rw [he, hr] at h
        norm_num at h
    refine ⟨‖p s t‖⁻¹ * (-t.val), ‖p s t‖⁻¹ * (1 - |t.val|),
      mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hp s t))) (sub_pos.mpr ht), ?_⟩
    rw [mul_smul, mul_smul, ← smul_add]
  let f (st : ℝ × J) := q st.1 st.2
  have hf : Continuous f :=
    hqc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  let A := {st : ℝ × J | ‖f st - u‖ = 1 ∧ ‖f st - v‖ ≤ 1}
  let B := {st : ℝ × J | ‖f st - u‖ = 1 ∧ 1 ≤ ‖f st - v‖}
  have hA : IsClosed A :=
    (isClosed_eq (hf.sub continuous_const).norm continuous_const).inter
      (isClosed_le (hf.sub continuous_const).norm continuous_const)
  have hB : IsClosed B :=
    (isClosed_eq (hf.sub continuous_const).norm continuous_const).inter
      (isClosed_le continuous_const (hf.sub continuous_const).norm)
  have cover : Set.Icc (0 : ℝ) 1 ⊆ Prod.fst '' A ∪ Prod.fst '' B := by
    intro s _
    obtain ⟨t, ht⟩ := any s
    rcases le_total ‖q s t - v‖ 1 with h | h
    · exact .inl ⟨(s,t), ⟨ht,h⟩, rfl⟩
    · exact .inr ⟨(s,t), ⟨ht,h⟩, rfl⟩
  let t0 : J := ⟨0, by constructor <;> norm_num⟩
  have first : (Set.Icc (0 : ℝ) 1 ∩ Prod.fst '' A).Nonempty := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, (0,t0), ?_, rfl⟩
    change ‖q 0 0 - u‖ = 1 ∧ ‖q 0 0 - v‖ ≤ 1
    rw [show q 0 0 = v by simp [q, p, h0, hv], norm_sub_rev v u, huv, sub_self, norm_zero]
    exact ⟨rfl, zero_le_one⟩
  have last : (Set.Icc (0 : ℝ) 1 ∩ Prod.fst '' B).Nonempty := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, (1,t0), ?_, rfl⟩
    change ‖q 1 0 - u‖ = 1 ∧ 1 ≤ ‖q 1 0 - v‖
    rw [show q 1 0 = u - v by simp [q, p, h1, huv], sub_right_comm u v u, sub_self, zero_sub,
      norm_neg, hv]
    have h := norm_add_le (v + v - u) u
    have hvv : ‖v + v‖ = 2 := by rw [← two_smul ℝ, norm_smul, hv]; norm_num
    rw [sub_add_cancel, hvv, hu] at h
    rw [show u - v - v = -(v + v - u) by abel, norm_neg]
    exact ⟨rfl, by linarith⟩
  obtain ⟨s, _, ⟨⟨s₁,t₁⟩, ha, e₁⟩, ⟨⟨s₂,t₂⟩, hb, e₂⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _
      (isClosedMap_fst_of_compactSpace _ hA) (isClosedMap_fst_of_compactSpace _ hB)
      cover first last
  change s₁ = s at e₁
  change s₂ = s at e₂
  subst s₁ s₂
  obtain ⟨a,b,hb',h₁⟩ := coeff s t₁ ha.1
  obtain ⟨c,d,hd,h₂⟩ := coeff s t₂ hb.1
  exact between hu (hqu s t₁) ha.1 (hqu s t₂) hb.1 hb' hd h₁ h₂ ha.2 hb.2

end Petty

/-- Lemma 4.1. Every normed real space of dimension at least three contains
four points with all six mutual distances equal to one. -/
theorem petty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : 3 ≤ Module.finrank ℝ X) : ∃ p : Fin 4 → X, Equilateral p := by
  obtain ⟨u,v,hu,hv,huv⟩ := unit_triangle (X := X) (by omega)
  obtain ⟨w, hw, h0, h1, hne⟩ := Petty.rotate hX hu hv huv
  obtain ⟨z, hz, hzu, hzv⟩ := Petty.extend hu hv huv w hw h0 h1 hne
  refine ⟨![0, u, v, z], ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [norm_sub_rev u z, norm_sub_rev v z, norm_sub_rev v u]

end GraphPuzzles.VectorFlows
