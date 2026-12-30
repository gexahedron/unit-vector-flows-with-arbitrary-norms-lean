module

public import GraphPuzzles.UnitFlows.Cob
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Barycentric subdivision on cochains

An ordered list represents an oriented simplex. The empty list represents the
augmentation. Subdivide the faces and cone them to the barycenter. This
construction commutes with both coboundary and linear transformations.

The mesh estimate is uniform over simplices of bounded diameter and dimension.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def bary (l : List X) : X := (l.length : ℝ)⁻¹ • l.sum

private lemma bary_map (T : X →ₗ[ℝ] Y) (l : List X) : bary (l.map T) = T (bary l) := by
  simp [bary, map_list_sum]

private lemma bary_mem {S : Set X} (hS : Convex ℝ S) {l : List X}
    (hl : ∀ x ∈ l, x ∈ S) (hne : l ≠ []) : bary l ∈ S := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    have hx := hl x (List.mem_cons_self ..)
    by_cases he : l = []
    · simpa [he, bary] using hx
    have hy := ih (fun y h => hl y (List.mem_cons_of_mem _ h)) he
    have hn : 0 < (l.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr he
    have hm : 0 < (l.length : ℝ) + 1 := by positivity
    have hcomb : ((l.length : ℝ) + 1)⁻¹ + ((l.length : ℝ) + 1)⁻¹ * l.length = 1 := by
      field_simp
      ring
    have h := hS hx hy (by positivity) (by positivity) hcomb
    simpa only [bary, List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons, smul_add,
      smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one] using h

private lemma sum_dist_bound (x : X) (l : List X) {D : ℝ}
    (h : ∀ y ∈ l, dist y x ≤ D) :
    ‖l.sum - (l.length : ℝ) • x‖ ≤ l.length * D := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hy := h y (List.mem_cons_self ..)
    rw [dist_eq_norm] at hy
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    rw [show y + l.sum - ((l.length : ℝ) + 1) • x =
        (y - x) + (l.sum - (l.length : ℝ) • x) by module]
    exact (norm_add_le ..).trans <| by linarith

def ratio (N : ℕ) : ℝ := N / ((N : ℝ) + 1)

private lemma ratio_nonneg (N : ℕ) : 0 ≤ ratio N := by unfold ratio; positivity

private lemma ratio_lt_one (N : ℕ) : ratio N < 1 := by
  unfold ratio
  exact (div_lt_one (by positivity)).2 (by linarith)

private lemma bary_dist_le {D : ℝ} (hD : 0 ≤ D) {N : ℕ} {l : List X} (hlen : l.length ≤ N)
    (hd : ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ D) (x : X) (hx : x ∈ l) :
    dist x (bary l) ≤ ratio N * D := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hx
  have ha := sum_dist_bound x a (D := D)
    (fun y hy => hd y (by simp [hy]) x (by simp))
  have hb := sum_dist_bound x b (D := D)
    (fun y hy => hd y (by simp [hy]) x (by simp))
  let n := ((a ++ x :: b).length : ℝ)
  have hn : n = a.length + ((b.length : ℝ) + 1) := by simp [n]
  have hnp : 0 < n := by rw [hn]; positivity
  have hnN : n ≤ N := by unfold n; exact_mod_cast hlen
  rw [dist_comm, dist_eq_norm]
  change ‖n⁻¹ • (a ++ x :: b).sum - x‖ ≤ _
  rw [show n⁻¹ • (a ++ x :: b).sum - x = n⁻¹ • ((a ++ x :: b).sum - n • x) by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hnp.ne', one_smul]]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnp.le)]
  have hs : ‖(a ++ x :: b).sum - n • x‖ ≤ (n - 1) * D := by
    rw [show (a ++ x :: b).sum - n • x =
        (a.sum - (a.length : ℝ) • x) + (b.sum - (b.length : ℝ) • x) by
      rw [List.sum_append, List.sum_cons, hn]; module]
    apply (norm_add_le ..).trans
    rw [hn]
    linarith
  apply (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hnp.le)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hD
  rw [← div_eq_inv_mul, ratio, div_le_div_iff₀ hnp (by positivity)]
  nlinarith

-- The extra parameter bounds the recursion along a flag of faces.
def sdAux : ℕ → Co X → Co X
  | 0, f => f
  | n+1, f => fun l => if l = [] then f [] else
      cob (sdAux n (fun t => f (bary l :: t))) l

private lemma sdAux_succ (n : ℕ) (f : Co X) {l : List X} (hl : l ≠ []) :
    sdAux (n+1) f l = cob (sdAux n (fun t => f (bary l :: t))) l := by
  simp only [sdAux, ite_eq_right hl]

private lemma sdAux_sub (n : ℕ) (f g : Co X) (l : List X) :
    sdAux n (fun t => f t - g t) l = sdAux n f l - sdAux n g l := by
  induction n generalizing f g l with
  | zero => rfl
  | succ n ih =>
    by_cases hl : l = []
    · simp [sdAux, hl]
    simp only [sdAux, ite_eq_right hl]
    rw [← cob_minus]
    exact cob_congr_faces _ (fun _ _ _ => ih _ _ _)

private lemma sdAux_cob (n : ℕ) (f : Co X) (l : List X) :
    sdAux (n+1) (cob f) l = cob (sdAux n f) l := by
  induction n generalizing f l with
  | zero =>
    by_cases hl : l = []
    · simp [sdAux, hl, cob]
    rw [sdAux_succ _ _ hl]
    simp only [sdAux, cob]
    rw [cob_minus, cob_cob, sub_zero]
  | succ n ih =>
    by_cases hl : l = []
    · simp [sdAux, hl, cob]
    rw [sdAux_succ _ _ hl]
    let g : Co X := fun t => f (bary l :: t)
    change cob (sdAux (n+1) (fun t => f t - cob g t)) l = _
    have h : sdAux (n+1) (fun t => f t - cob g t) =
        fun t => sdAux (n+1) f t - cob (sdAux n g) t := by
      funext t
      rw [sdAux_sub, ih]
    rw [h, cob_minus, cob_cob, sub_zero]

private lemma sdAux_map (n : ℕ) (T : X →ₗ[ℝ] Y) (f : Co Y) (l : List X) :
    sdAux n f (l.map T) = sdAux n (fun t => f (t.map T)) l := by
  induction n generalizing f l with
  | zero => rfl
  | succ n ih =>
    by_cases hl : l = []
    · simp [sdAux, hl]
    have hne : l.map T ≠ [] := by simpa using hl
    simp only [sdAux, ite_eq_right hne, ite_eq_right hl, bary_map, List.map_cons, cob_map T _ l]
    exact cob_congr_faces _ (fun _ _ _ => ih _ _)

/-- The ordinary barycentric subdivision operator on cochains. -/
def sd (f : Co X) (l : List X) : K := sdAux l.length f l

theorem sd_cob (f : Co X) : sd (cob f) = cob (sd f) := by
  funext l
  cases l with
  | nil => rfl
  | cons x l =>
    simp only [sd, List.length_cons, sdAux_cob]
    apply cob_congr_faces
    intro t ht _
    rw [List.length_cons, Nat.add_right_cancel_iff] at ht
    rw [sd, ht]

/-- Perform `n` subdivisions. -/
def sdN : ℕ → Co X → Co X
  | 0, f => f
  | n+1, f => sd (sdN n f)

theorem sdN_cob (n : ℕ) (f : Co X) : sdN n (cob f) = cob (sdN n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sdN, sdN, ih, sd_cob]

@[simp] theorem sdN_singleton (n : ℕ) (f : Co X) (x : X) : sdN n f [x] = f [x] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [sdN, sd, sdAux, bary, cob] using ih

theorem sdN_map (n : ℕ) (T : X →ₗ[ℝ] Y) (f : Co Y) (l : List X) :
    sdN n f (l.map T) = sdN n (fun t => f (t.map T)) l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [sdN, sdN, sd, sd, List.length_map, sdAux_map]
    rw [funext ih]

theorem sdN_sub (n : ℕ) (f g : Co X) (l : List X) :
    sdN n (fun t => f t - g t) l = sdN n f l - sdN n g l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [sdN, sdN, sdN, funext ih]
    exact sdAux_sub _ _ _ _

theorem sdN_add (n : ℕ) (f g : Co X) (l : List X) :
    sdN n (fun t => f t + g t) l = sdN n f l + sdN n g l := by
  have hz : sdN n (fun _ : List X => 0) l = 0 := by simpa using sdN_sub n f f l
  have h := sdN_sub n f (fun t => 0 - g t) l
  rw [sdN_sub n (fun _ => 0) g, hz] at h
  simpa using h

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private lemma cob_vanish {f : Co X} (l : List X)
    (h : ∀ t : List X, t.length + 1 = l.length → t ⊆ l → f t = 0) : cob f l = 0 := by
  rw [cob_congr_faces (g := fun _ => 0) l h]
  clear h
  induction l with
  | nil => rfl
  | cons x l ih => simp only [cob, ih, sub_self]

-- In a flag of faces every barycenter except the outermost is a convex
-- combination of points of a proper face. All such points are in the same
-- smaller ball about the outer barycenter.
private lemma sdAux_mesh (n : ℕ) {N : ℕ} {D : ℝ} (hD : 0 ≤ D) {S : Set X}
    (hS : Convex ℝ S) (f : Co X) (l : List X) (hn : l.length = n) (hlen : l.length ≤ N)
    (hl : ∀ x ∈ l, x ∈ S) (hd : ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ D)
    (hf : ∀ t : List X, t.length = l.length → (∀ x ∈ t, x ∈ S) →
      (∀ x ∈ t, ∀ y ∈ t, dist x y ≤ ratio N * D) → f t = 0) :
    sdAux n f l = 0 := by
  induction n generalizing l f S with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp hn
    subst l
    exact hf [] rfl (by simp) (by simp)
  | succ n ih =>
    have hne : l ≠ [] := by simp [← List.length_eq_zero_iff, hn]
    rw [sdAux_succ _ _ hne]
    apply cob_vanish
    intro t ht hsub
    let S' := S ∩ Metric.closedBall (bary l) (ratio N * D)
    have hS' : Convex ℝ S' := hS.inter (convex_closedBall _ _)
    have htS : ∀ x ∈ t, x ∈ S' := fun x hx =>
      ⟨hl x (hsub hx), bary_dist_le hD hlen hd x (hsub hx)⟩
    have htd : ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ D :=
      fun x hx y hy => hd x (hsub hx) y (hsub hy)
    apply ih hS' _ t (by omega) (by omega) htS htd
    intro u hu huS hud
    apply hf (bary l :: u) (by simpa [hu] using ht)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact bary_mem hS hl hne
      · exact (huS x hx).1
    · intro x hx y hy
      rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
      · rw [dist_self]; exact mul_nonneg (ratio_nonneg _) hD
      · rw [dist_comm]; exact (huS y hy).2
      · exact (huS x hx).2
      · exact hud x hx y hy

private lemma sdN_mesh (n : ℕ) {N : ℕ} {D : ℝ} (hD : 0 ≤ D) {S : Set X}
    (hS : Convex ℝ S) (f : Co X) (l : List X) (hlen : l.length ≤ N)
    (hl : ∀ x ∈ l, x ∈ S) (hd : ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ D)
    (hf : ∀ t : List X, t.length = l.length → (∀ x ∈ t, x ∈ S) →
      (∀ x ∈ t, ∀ y ∈ t, dist x y ≤ ratio N ^ n * D) → f t = 0) :
    sdN n f l = 0 := by
  induction n generalizing l D with
  | zero =>
    exact hf l rfl hl (by simpa using hd)
  | succ n ih =>
    rw [sdN, sd]
    apply sdAux_mesh _ hD hS _ _ rfl hlen hl hd
    intro t ht htS htd
    apply ih (mul_nonneg (ratio_nonneg N) hD) _ (ht.le.trans hlen) htS htd
    intro u hu huS hud
    apply hf u (hu.trans ht) huS
    simpa only [pow_succ, mul_assoc] using hud

/-- The subdivision depth can be chosen uniformly before specifying the
ambient convex set, the simplex or the cochain. -/
theorem sdN_fine (N : ℕ) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {S : Set X}, Convex ℝ S →
      ∀ (f : Co X) (l : List X), l.length ≤ N → (∀ x ∈ l, x ∈ S) →
      (∀ x ∈ l, ∀ y ∈ l, dist x y ≤ D) →
      (∀ t : List X, t.length = l.length → (∀ x ∈ t, x ∈ S) →
        (∀ x ∈ t, ∀ y ∈ t, dist x y < ε) → f t = 0) → sdN n f l = 0 := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg N) (ratio_lt_one N)).mul_const D
  rw [zero_mul] at hp
  obtain ⟨n₀, h⟩ := Filter.eventually_atTop.1 (hp.eventually (gt_mem_nhds hε))
  refine ⟨n₀, ?_⟩
  intro n hn S hS f l hlen hl hd hf
  apply sdN_mesh n hD hS f l hlen hl hd
  intro t ht htS htd
  exact hf t ht htS fun x hx y hy => (htd x hx y hy).trans_lt (h n hn)

/-- A potential difference telescopes along any subdivided edge. -/
theorem sdN_pair (n : ℕ) {S : Set X} (hS : Convex ℝ S) (f : Co X) (g : X → K)
    (hf : ∀ x ∈ S, ∀ y ∈ S, f [x,y] = g y - g x) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    sdN n f [x,y] = g y - g x := by
  induction n generalizing x y with
  | zero => exact hf x hx y hy
  | succ n ih =>
    have hb := bary_mem hS (l := [x,y]) (by simp [hx, hy]) (by simp)
    rw [sdN]
    change sd (sdN n f) [x,y] = _
    have h : ∀ p q : X, sd (sdN n f) [p,q] =
        sdN n f [bary [p,q],q] - sdN n f [bary [p,q],p] := by
      intro p q
      simp only [sd, List.length_cons, List.length_nil, sdAux, List.cons_ne_nil, ite_false, cob,
        sub_zero]
      simp [bary]
    rw [h, ih hb hy, ih hb hx]
    abel

end GraphPuzzles.UnitFlows
