module

public import GraphPuzzles.Degree.Basic

@[expose] public section

/-!
# Finite additivity of degree

The binary formula splits off one open set from the union of the others.
The empty family accounts for domains without zeros.
-/

namespace BrouwerDegree

variable {n : ℕ}

/-- The finite form of (D1), including admissibility of every restriction. -/
theorem finite_additivity (D : Set (Space n) → (Space n → Space n) → ℤ)
    (hadd : ∀ {U V W : Set (Space n)} {f : Space n → Space n}, Admissible U f →
      IsOpen V → IsOpen W → V ⊆ U → W ⊆ U → Disjoint V W → zeros U f ⊆ V ∪ W →
      Admissible V f ∧ Admissible W f ∧ D U f = D V f + D W f)
    (hzero : ∀ {U : Set (Space n)} {f : Space n → Space n}, Admissible U f →
      (∀ x ∈ U, f x ≠ 0) → D U f = 0)
    {U : Set (Space n)} {f : Space n → Space n} (h : Admissible U f)
    {ι : Type} [Fintype ι] (V : ι → Set (Space n)) (ho : ∀ i, IsOpen (V i))
    (hv : ∀ i, V i ⊆ U) (hd : Pairwise (Function.onFun Disjoint V))
    (hz : zeros U f ⊆ ⋃ i, V i) :
    (∀ i, Admissible (V i) f) ∧ D U f = ∑ i, D (V i) f := by
  classical
  have aux (s : Finset ι) (W : Set (Space n)) (hw : Admissible W f)
      (hs : ∀ i ∈ s, V i ⊆ W) (hc : ∀ x ∈ zeros W f, ∃ i ∈ s, x ∈ V i) :
      (∀ i ∈ s, Admissible (V i) f) ∧ D W f = ∑ i ∈ s, D (V i) f := by
    induction s using Finset.induction_on generalizing W with
    | empty =>
      refine ⟨by simp, ?_⟩
      rw [Finset.sum_empty]
      apply hzero hw
      intro x hx he
      obtain ⟨i, hi, _⟩ := hc x ⟨hx, he⟩
      exact Finset.notMem_empty i hi
    | @insert i s hi ih =>
      let R := ⋃ j ∈ s, V j
      have hr : IsOpen R := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
      have hsub : R ⊆ W := by
        intro x hx
        obtain ⟨j, hj, hjx⟩ := Set.mem_iUnion₂.mp hx
        exact hs j (Finset.mem_insert_of_mem hj) hjx
      have hdis : Disjoint (V i) R := by
        refine Set.disjoint_left.mpr ?_
        intro x hx hx'
        obtain ⟨j, hj, hjx⟩ := Set.mem_iUnion₂.mp hx'
        have hij : i ≠ j := by rintro rfl; exact hi hj
        exact Set.disjoint_left.mp (hd hij) hx hjx
      have hcover : zeros W f ⊆ V i ∪ R := by
        intro x hx
        obtain ⟨j, hj, hjx⟩ := hc x hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl hjx
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, hjx⟩)
      obtain ⟨hai, har, eq⟩ :=
        hadd hw (ho i) hr (hs i (Finset.mem_insert_self _ _)) hsub hdis hcover
      obtain ⟨has, hsumeq⟩ := ih R har
        (fun j hj _ hx => Set.mem_iUnion₂.mpr ⟨j, hj, hx⟩)
        (fun _ hx => by simpa only [exists_prop] using Set.mem_iUnion₂.mp hx.1)
      refine ⟨?_, by rw [eq, hsumeq, Finset.sum_insert hi]⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hai
      · exact has j hj
  obtain ⟨ha, he⟩ := aux Finset.univ U h (fun i _ => hv i) (by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hz hx)
    exact ⟨i, Finset.mem_univ _, hi⟩)
  exact ⟨fun i => ha i (Finset.mem_univ i), he⟩

end BrouwerDegree
