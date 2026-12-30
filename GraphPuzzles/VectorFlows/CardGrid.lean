module

public import GraphPuzzles.VectorFlows.Basic
public import GraphPuzzles.VectorFlows.CardPlane
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Ordered differences of the four corners

The integer grid gives eight distinct nonzero ordered differences.
An isometric embedding preserves both the distances and the number of differences.
-/

namespace GraphPuzzles.VectorFlows

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def corners : Fin 4 → ℤ × ℤ := ![(0,0), (1,0), (0,1), (1,1)]

noncomputable def realPair (z : ℤ × ℤ) : ℝ × ℝ := (z.1, z.2)

private theorem realPair_injective : Function.Injective realPair := by
  intro x y he
  simpa [realPair, Prod.ext_iff] using he

private theorem realPair_sub (x y : ℤ × ℤ) : realPair (x - y) = realPair x - realPair y := by
  simp [realPair]

private theorem corners_equilateral : Equilateral (realPair ∘ corners) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
    norm_num [corners, realPair, Prod.norm_def, Real.norm_eq_abs, max_def]

private def cornerDifferences : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin 4)).offDiag.image (fun e => corners e.1 - corners e.2)

private theorem corner_count : cornerDifferences.card = 8 := by decide

noncomputable def squarePoints (T : (ℝ × ℝ) →ₗᵢ[ℝ] X) : Fin 4 → X :=
  T ∘ realPair ∘ corners

theorem squarePoints_eq {u v : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hp : ‖u + v‖ = 1) (hm : ‖u - v‖ = 1) :
    squarePoints (squareEmbedding hu hv hp hm) = ![0, u, v, u+v] := by
  funext i
  change (realPair (corners i)).1 • u + (realPair (corners i)).2 • v = _
  fin_cases i <;> simp [realPair, corners]

theorem square_embedding_of_plane (hs : SquarePlane X) : Nonempty ((ℝ × ℝ) →ₗᵢ[ℝ] X) := by
  obtain ⟨u, v, h⟩ := hs
  have hu : ‖u‖ = 1 := by simpa using h 1 0
  have hv : ‖v‖ = 1 := by simpa using h 0 1
  have hp : ‖u + v‖ = 1 := by simpa using h 1 1
  have hm : ‖u - v‖ = 1 := by simpa [sub_eq_add_neg] using h 1 (-1)
  exact ⟨squareEmbedding hu hv hp hm⟩

theorem square_equilateral (T : (ℝ × ℝ) →ₗᵢ[ℝ] X) : Equilateral (squarePoints T) := by
  intro i j hij
  simp only [squarePoints, Function.comp_apply, ← map_sub, T.norm_map]
  exact corners_equilateral i j hij

theorem square_differences (T : (ℝ × ℝ) →ₗᵢ[ℝ] X) :
    (Differences (squarePoints T)).encard = 8 := by
  have he : Differences (squarePoints T) = (T ∘ realPair) '' (cornerDifferences : Set (ℤ × ℤ)) := by
    ext x
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      refine ⟨corners i - corners j, Finset.mem_image.mpr ⟨(i,j), by simp [hij], rfl⟩, ?_⟩
      simp only [squarePoints, Function.comp_apply, realPair_sub, map_sub]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hz
      refine ⟨i, j, (Finset.mem_offDiag.mp hij).2.2, ?_⟩
      simp only [squarePoints, Function.comp_apply, realPair_sub, map_sub]
  rw [he, (T.injective.comp realPair_injective).encard_image, Set.encard_coe_eq_coe_finsetCard,
    corner_count]
  norm_num

end GraphPuzzles.VectorFlows
