module

public import GraphPuzzles.UnitFlows.CyclicZero
public import GraphPuzzles.UnitFlows.Geometry
public import GraphPuzzles.UnitFlows.Extension

@[expose] public section

/-!
# Coplanar unit flows in every norm

On the cones carrying the cyclic action the gauge is bounded below.
Use half that bound for the collar of the extension. A zero of the
extension contradicts the assumption that there is no flow.
-/

namespace GraphPuzzles.UnitFlows

theorem strict_hasFlow (N : Seminorm ℝ E) (hN : Positive N) (hs : Strict N) :
    HasFlow N := by
  by_contra hn
  obtain ⟨L, hL, hb⟩ := exists_bound N hN
  obtain ⟨ε, he, he', hc⟩ := collar
    (a := pole (-1) (-1)) (b := pole 1 (-1)) (c := pole 1 1) (d := pole (-1) 1)
    (fun _ hn _ hl _ hx => support_pos hn hl hx)
  have hrot (x : X) (i : ℕ) : gauge (turn^[i] x) = gauge x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', gauge_turn, ih]
  obtain ⟨x, hx⟩ := cyclic_zero (extension N L ε) (extension_continuous N hN L he)
    (extension_pole N hL he he') (by
      intro n hm l hl x hx i
      apply extension_turn N L he
      rw [hrot]
      exact hc n hm l hl x hx)
  exact extension_ne hN hs hn hL hb he x hx

/-- The coplanarity assertion of Theorem 5.1 in cyclic coordinates. -/
theorem hasFlow (N : Seminorm ℝ E) (hN : Positive N) : HasFlow N :=
  of_strict strict_hasFlow N hN

end GraphPuzzles.UnitFlows
