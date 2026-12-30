module

public import GraphPuzzles.UnitFlows.Labels
public import GraphPuzzles.UnitFlows.Space
public import GraphPuzzles.UnitFlows.Fine
public import GraphPuzzles.UnitFlows.Cochain
public import GraphPuzzles.UnitFlows.Fixed

@[expose] public section

/-!
# Winding on the fixed square

On each side of the square one label is excluded by the sign of the
corresponding length error. On a fine subdivision no consecutive labels
are opposite. The count of the directed edge from positive α to positive β
is therefore a potential difference on each side.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

open Filter Topology

namespace Square

def sgn (j : Bool) : ℝ := if j then 1 else -1

def pt (i j : Bool) (t : ℝ) : X :=
  if i then pole (sgn j) t else pole t (sgn j)

def allowed (i j : Bool) (l : Label) : Prop :=
  l = .inl (i,j) ∨ ∃ k, l = .inl (!i,k)

def pot (i j : Bool) (l : Label) : K :=
  if !j then 0 else
  if i then (if l = .inl (false,true) then 1 else 0)
  else (if l = .inl (true,true) then -1 else 0)

abbrev posA : Label := .inl (true,true)
abbrev posB : Label := .inl (false,true)

lemma potential (i j : Bool) {x y : Label}
    (hx : allowed i j x) (hy : allowed i j y)
    (hg : labelData.good [x,y].toFinset) :
    edgeCo posA posB [x,y] = pot i j y - pot i j x := by
  rcases hx with rfl | ⟨a,rfl⟩ <;> rcases hy with rfl | ⟨b,rfl⟩
  · cases i <;> cases j <;> rfl
  · cases i <;> cases j <;> cases b <;> rfl
  · cases i <;> cases j <;> cases a <;> rfl
  · have hab : a = b := labelData_sign hg (i := !i) (by simp) (by simp)
    subst b
    cases i <;> cases j <;> cases a <;> rfl

lemma on_side (i j p q : Bool) {x : X}
    (hx : x ∈ convexHull ℝ {z | z ∈ [pt i j (sgn p), pt i j (sgn q)]}) :
    ∃ t, |t| ≤ 1 ∧ x = pt i j t := by
  have he (u v : X) : {z | z ∈ [u,v]} = ({u,v} : Set X) := by ext; simp
  rw [he, convexHull_pair] at hx
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
  refine ⟨a * sgn p + b * sgn q, ?_, ?_⟩
  · cases p <;> cases q <;> simp [sgn, abs_le] <;> constructor <;> linarith
  · have h : a * sgn j + b * sgn j = sgn j := by rw [← add_mul, hab, one_mul]
    cases i <;> simp [pt, pole, h]

lemma side_count (L : X → Label)
    (loc : ∀ x, ∃ s, labelData.good s ∧ ∀ᶠ z in 𝓝 x, L z ∈ s)
    (hL : ∀ i j t, |t| ≤ 1 → allowed i j (L (pt i j t)))
    (i j p q : Bool) :
    ∀ᶠ k in atTop,
      sdN k (fun r => edgeCo posA posB (r.map L)) [pt i j (sgn p),pt i j (sgn q)] =
        pot i j (L (pt i j (sgn q))) - pot i j (L (pt i j (sgn p))) := by
  let a := pt i j (sgn p)
  let b := pt i j (sgn q)
  let g : Co X := fun l => match l with
    | [x] => pot i j (L x)
    | _ => 0
  filter_upwards [eventually_good labelData L loc [a,b]] with k hk
  have e : cob (sdN k g) [a,b] = pot i j (L b) - pot i j (L a) := by
    simp [cob, g]
  change sdN k _ [a,b] = pot i j (L b) - pot i j (L a)
  rw [← e, ← sdN_cob, ← sub_eq_zero, ← sdN_sub]
  apply hk
  intro r hr hs hg
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp hr
  have hx := hs x (by simp)
  have hy := hs y (by simp)
  obtain ⟨u,hu,rfl⟩ := on_side i j p q hx
  obtain ⟨v,hv,rfl⟩ := on_side i j p q hy
  apply sub_eq_zero.mpr
  simpa [cob, g] using potential i j (hL _ _ _ hu) (hL _ _ _ hv) hg


lemma signs {a : ℝ} {j k : Bool} (h : signOK (sgn j) a)
    (hs : 0 < (if k then 1 else -1 : ℝ) * a) : k = j := by
  cases j
  · have hn := h.1 rfl
    cases k <;> simp at hs ⊢
    linarith
  · have hp := h.2 rfl
    cases k <;> simp at hs ⊢
    linarith

lemma side_label (F : X → Y) (hn : ∀ x, F x ≠ 0)
    (hp : ∀ u v : ℝ, max |u| |v| = 1 → ∃ a b : ℝ,
      F (pole u v) = (0, fun _ => a, fun _ => b) ∧ signOK u a ∧ signOK v b)
    (i j : Bool) (t : ℝ) (ht : |t| ≤ 1) : allowed i j (lab (F (pt i j t))) := by
  have hj : |sgn j| = 1 := by cases j <;> simp [sgn]
  have nonzero (u v a b : ℝ) (h : F (pole u v) = (0, fun _ => a, fun _ => b)) :
      a ≠ 0 ∨ b ≠ 0 := by
    by_contra! e
    exact hn (pole u v) (by rw [h, e.1, e.2]; rfl)
  cases i
  · obtain ⟨a,b,he,_,hb⟩ := hp t (sgn j) (by rw [hj, max_eq_right ht])
    obtain ⟨i,k,hl,hk⟩ := lab_fixed a b (nonzero _ _ _ _ he)
    rw [show pt false j t = pole t (sgn j) from rfl, he, hl]
    cases i
    · exact .inl (by rw [signs hb hk])
    · exact .inr ⟨k,rfl⟩
  · obtain ⟨a,b,he,ha,_⟩ := hp (sgn j) t (by rw [hj, max_eq_left ht])
    obtain ⟨i,k,hl,hk⟩ := lab_fixed a b (nonzero _ _ _ _ he)
    rw [show pt true j t = pole (sgn j) t from rfl, he, hl]
    cases i
    · exact .inr ⟨k,rfl⟩
    · exact .inl (by rw [signs ha hk])

lemma corner {L : X → Label}
    (hL : ∀ i j t, |t| ≤ 1 → allowed i j (L (pt i j t))) (u v : Bool) :
    L (pole (sgn u) (sgn v)) = .inl (true,u) ∨
    L (pole (sgn u) (sgn v)) = .inl (false,v) := by
  have he (j : Bool) : |sgn j| ≤ 1 := by cases j <;> simp [sgn]
  rcases hL true u (sgn v) (he v) with h | ⟨i,h⟩
  · exact Or.inl h
  rcases hL false v (sgn u) (he u) with h' | ⟨j,h'⟩
  · exact Or.inr h'
  · have hh : (Sum.inl (false,i) : Label) = .inl (true,j) := h.symm.trans h'
    simp at hh

end Square

open Square

theorem square_count (F : X → Y) (hf : Continuous F) (hn : ∀ x, F x ≠ 0)
    (hp : ∀ u v : ℝ, max |u| |v| = 1 → ∃ a b : ℝ,
      F (pole u v) = (0, fun _ => a, fun _ => b) ∧ signOK u a ∧ signOK v b) :
    ∀ᶠ k in atTop,
      sdN k (fun r => edgeCo posA posB (r.map (fun x => lab (F x))))
        [pole (-1) (-1),pole 1 (-1)] +
      sdN k (fun r => edgeCo posA posB (r.map (fun x => lab (F x))))
        [pole 1 (-1),pole 1 1] +
      sdN k (fun r => edgeCo posA posB (r.map (fun x => lab (F x))))
        [pole 1 1,pole (-1) 1] +
      sdN k (fun r => edgeCo posA posB (r.map (fun x => lab (F x))))
        [pole (-1) 1,pole (-1) (-1)] = 1 := by
  let L := fun x => lab (F x)
  have loc (x : X) : ∃ s, labelData.good s ∧ ∀ᶠ z in 𝓝 x, L z ∈ s := by
    obtain ⟨s,hg,hs⟩ := lab_nhds (F x) (hn x)
    exact ⟨s,hg,hf.continuousAt.eventually hs⟩
  have hL : ∀ i j t, |t| ≤ 1 → allowed i j (L (pt i j t)) := side_label F hn hp
  have e := side_count L loc hL
  filter_upwards [e false false false true, e true true false true,
    e false true true false, e true false true false] with k h₁ h₂ h₃ h₄
  have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h₁ h₂) h₃) h₄
  refine h.trans ?_
  have hb := corner hL true false
  have hc := corner hL true true
  have hd := corner hL false true
  simp only [pt, ite_true, Bool.false_eq_true, ite_false]
  rcases hb with hb|hb <;> rcases hc with hc|hc <;> rcases hd with hd|hd <;>
    rw [hb, hc, hd] <;> simp [pot]

end GraphPuzzles.UnitFlows
